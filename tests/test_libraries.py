"""Libraries of general mathematics that a run lets its agent search and read (core/open_lane/libraries.py;
open_lane.libraries): Mathlib, through the two tools the agent already has. On a small stand-in for Mathlib,
and on the Mathlib of the Lean project where that is there."""

from __future__ import annotations

import json
import os
import re
from pathlib import Path

import pytest

from core.open_lane import libraries, prompt
from core.open_lane import surface as surfaces
from core.open_lane.session import Session, ToolError
from core.run_config import RunConfigError, load_run_config, merge
from core.util import REPO_ROOT
from tests.test_stages import fake_project
from tests.test_surface import PROJECT

NET = "max2_tiny-v8-s0"
ENTRIES = [{"id": NET, "setting": "v8", "n_inputs": 64}]

LATTICE = """/-
Copyright: a stand-in for a file of Mathlib.
-/
import Mathlib.Order.Basic

variable {α : Type} [Lattice α] {a b c : α}

/-- The join is above its left argument. -/
theorem le_sup_of_le_left (h : c ≤ a) : c ≤ a ⊔ b :=
  le_trans h le_sup_left

@[simp] protected lemma sup_long_statement
    (h₁ : a ≤ c)
    (h₂ : b ≤ c) :
    a ⊔ b ≤ c := by
  exact sup_le h₁ h₂

-- a use of le_sup_of_le_left in a comment
"""
BASIC = """theorem uses_it (h : c ≤ a) : c ≤ a ⊔ b := le_sup_of_le_left h

lemma le_or_gt (a b : Nat) : a ≤ b ∨ b < a := Nat.le_or_gt a b

def double (n : Nat) : Nat := n + n
"""
CONVEX = """theorem ConvexOn.le_sup_of_mem (hf : True) : True := trivial
"""


def stand_in(tmp_path: Path, compiled=("Order/Lattice", "Order/Basic")) -> Path:
    """A Lean project with a three-file Mathlib as Lake keeps a package: its source, the compiled modules of two
    of its files, the revision in the project's manifest; and beside it what must stay out of reach."""
    project = fake_project(tmp_path)
    lib = project / ".lake" / "packages" / "mathlib"
    for rel, text in {"Mathlib/Order/Lattice.lean": LATTICE, "Mathlib/Order/Basic.lean": BASIC,
                      "Mathlib/Analysis/Convex/Jensen.lean": CONVEX, "Mathlib/Order/notes.md": "le_sup_of_le_left in a note",
                      "MathlibTest/secret.lean": "theorem le_sup_of_le_left_test : True := trivial",
                      "Mathlib.lean": "import Mathlib.Order.Lattice"}.items():
        (lib / rel).parent.mkdir(parents=True, exist_ok=True)
        (lib / rel).write_text(text)
    for rel in compiled:
        f = lib / ".lake" / "build" / "lib" / "lean" / "Mathlib" / (rel + ".olean")
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(b"")
    (project / "Rules").mkdir()  # a folder of the Lean project that no surface shows
    (project / "Rules" / "Hidden.lean").write_text("theorem a_rule_for_this_network : True := trivial")
    (project / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "abc123def4567890"}]}))
    libraries._FILES.clear()  # the listing is kept for the life of the process: each test has its own tree
    return project


def _cfg(tmp_path: Path, project: Path, **open_lane) -> dict:
    return {"run_id": "x", "model": "tests/max2_tiny", "backend": "fake", "rule_set": ["single", "skip"],
            "prompt_template": "open_lane_v6", "rounds_max": 3, "runs_dir": str(tmp_path / "runs"),
            "open_lane": {"enabled": True, "lean_project": str(project), **open_lane}}


def _session(tmp_path: Path, project: Path, name: str = "run", **open_lane) -> Session:
    cfg = merge(_cfg(tmp_path, project, **open_lane))
    return Session.create(tmp_path / name / "round_001" / "attempt_0" / "open_lane", cfg, "tests/max2_tiny", ENTRIES, tmp_path / name)


# the description file and the setting ------------------------------------------------------------
def test_mathlib_is_a_library_by_its_description_file_and_a_run_names_the_libraries_it_offers(tmp_path, stand_in_surface):
    """One file describes the library; no code names it. A run offers none unless it says so, and an unknown
    name is refused before the run starts."""
    assert libraries.known() == ["mathlib", "mechlib", "mechlib-plus"]
    lib = libraries.definition("mathlib")
    assert (lib["title"], lib["root"], lib["prefix"], lib["suffixes"]) == ("Mathlib", ".lake/packages/mathlib", "Mathlib/", [".lean"])
    assert lib["compiled"] == ".lake/build/lib/lean" and lib["package"] == "mathlib" and "import Mathlib.Order.Lattice" in lib["note"]
    code = "".join(p.read_text() for p in (REPO_ROOT / "core").rglob("*.py"))
    for name in libraries.known():  # the pipeline's code names no library: the description files do
        assert not re.search(rf"""["']{name}["']""", code), name
    project = stand_in(tmp_path)
    assert merge(_cfg(tmp_path, project))["open_lane"]["libraries"] == [] and libraries.of_run(merge(_cfg(tmp_path, project))) == []
    assert libraries.of_run(merge(_cfg(tmp_path, project, libraries=["mathlib"]))) == [lib]
    for bad, why in ((["mathlibx"], "no library 'mathlibx': the libraries are mathlib, mechlib, mechlib-plus"), ("mathlib", "must be a list of library names"),
                     (["mathlib", "mathlib"], "each once"), (["../x"], "no library")):
        with pytest.raises(RunConfigError, match=why):
            merge(_cfg(tmp_path, project, libraries=bad))
    with pytest.raises(libraries.LibraryError, match="it offers none"):
        libraries.named([], "mathlib")


def test_the_runs_prepared_for_repetition_offer_mathlib_and_the_runs_made_before_do_not():
    """The prepared runs give the agent everything, as runs on Mathlib give all of Mathlib: the whole of MechLib."""
    for name in ("linear-max4-ptl-3", "attn-max4-ptl-2", "rnn-2nd-argmax3-real-ptl-2", "rnn-2nd-argmax10-real-ptl-1",
                 "linear-max4-free-1", "attn-max4-free-1", "rnn-2nd-argmax3-real-free-1", "rnn-2nd-argmax10-real-free-1"):
        assert load_run_config(REPO_ROOT / "config" / "pilot" / f"{name}.yaml")["open_lane"]["libraries"] == ["mathlib", "mechlib-plus"], name
    for name in ("linear-max4-ptl-1", "attn-max4-ptl-1", "rnn-2nd-argmax3-real-ptl-1"):
        assert load_run_config(REPO_ROOT / "config" / "pilot" / f"{name}.yaml")["open_lane"]["libraries"] == [], name


# the files and the search ------------------------------------------------------------------------
def test_a_library_is_its_source_files_and_no_path_leaves_it(tmp_path):
    project = stand_in(tmp_path)
    lib = libraries.definition("mathlib")
    root = project / ".lake" / "packages" / "mathlib"
    assert [rel for rel, _ in libraries.files(lib, project)] == [
        "Mathlib/Analysis/Convex/Jensen.lean", "Mathlib/Order/Basic.lean", "Mathlib/Order/Lattice.lean"]
    assert libraries.served([lib], project, "Mathlib/Order/Lattice.lean") == root / "Mathlib" / "Order" / "Lattice.lean"
    outside = tmp_path / "outside.lean"
    outside.write_text("theorem outside : True := trivial")
    os.symlink(outside, root / "Mathlib" / "Order" / "Link.lean")
    os.symlink(project / "Rules", root / "Mathlib" / "Rules")
    libraries._FILES.clear()
    for path in ("Mathlib/../../../Rules/Hidden.lean", "/etc/passwd", "Rules/Hidden.lean", "MathlibTest/secret.lean",
                 "Mathlib/Order/notes.md", "Mathlib/Order/Lattice.olean", "Mathlib/Order/Link.lean", "Mathlib/Rules/Hidden.lean",
                 "Mathlib/Order/Missing.lean", "Mathlib/Order", "Mathlib.lean", 7, None):
        assert libraries.served([lib], project, path) is None, path
    assert libraries.served([], project, "Mathlib/Order/Lattice.lean") is None
    # the listing follows no link either: neither the linked file nor the linked folder is searched
    assert len(libraries.files(lib, project)) == 3
    found = libraries.search(lib, project, re.compile("outside|a_rule_for_this_network|le_sup_of_le_left_test"), 10)
    assert found["total"] == 0 and found["files_searched"] == 3


def test_a_search_puts_declarations_first_with_their_statement_and_counts_every_match(tmp_path):
    project = stand_in(tmp_path)
    lib = libraries.definition("mathlib")
    found = libraries.search(lib, project, re.compile("le_sup_of_le_left"), 10)
    # the theorem itself first, though a file before it uses the name: a one-line lemma whose proof uses it is a use
    assert found["hits"] == [
        "Mathlib/Order/Lattice.lean:9: theorem le_sup_of_le_left (h : c ≤ a) : c ≤ a ⊔ b :=",
        "Mathlib/Order/Basic.lean:1: theorem uses_it (h : c ≤ a) : c ≤ a ⊔ b := le_sup_of_le_left h",
        "Mathlib/Order/Lattice.lean:18: -- a use of le_sup_of_le_left in a comment"]
    assert (found["total"], found["declarations"], found["files_searched"], found["stopped"]) == (3, 1, 3, False)
    # a statement on several lines comes whole, on one line, up to its `:=`; attributes and modifiers stand before it
    long = libraries.search(lib, project, re.compile("sup_long_statement"), 10)
    assert long["hits"] == ["Mathlib/Order/Lattice.lean:12: @[simp] protected lemma sup_long_statement (h₁ : a ≤ c) (h₂ : b ≤ c) : a ⊔ b ≤ c := by"]
    # the search is of the statement's text too, and `under` keeps it to a folder
    assert [h.split(":")[0] for h in libraries.search(lib, project, re.compile(r"≤ .* ⊔"), 10)["hits"]] == [
        "Mathlib/Order/Basic.lean", "Mathlib/Order/Lattice.lean"]
    assert libraries.search(lib, project, re.compile("theorem|lemma"), 10, under="Mathlib/Analysis")["hits"] == [
        "Mathlib/Analysis/Convex/Jensen.lean:1: theorem ConvexOn.le_sup_of_mem (hf : True) : True := trivial"]
    assert libraries.search(lib, project, re.compile("theorem"), 10, under="Mathlib/Analysis")["files_searched"] == 1
    for bad in ("CompactCheck", "../Mathlib", "/Mathlib"):
        with pytest.raises(libraries.LibraryError, match="under must"):
            libraries.search(lib, project, re.compile("x"), 10, under=bad)
    # more matches than are shown: the count is of all of them
    few = libraries.search(lib, project, re.compile("."), 2)
    assert len(few["hits"]) == 2 and few["total"] == 18 and few["declarations"] == 2  # every line that is not empty
    # a search that runs out of time stops between files and says so
    assert libraries.search(lib, project, re.compile("."), 2, seconds=-1.0)["stopped"]


def test_what_a_run_records_of_a_library_and_that_it_must_be_there(tmp_path):
    project = stand_in(tmp_path)
    lib = libraries.definition("mathlib")
    s = libraries.status(lib, project)
    assert s == {"name": "mathlib", "title": "Mathlib", "files": 3, "modules": 3, "compiled": 2, "revision": "abc123def4567890",
                 "left_out": []}
    assert libraries.status_line(s) == ("Mathlib at abc123def456: 3 source files the agent can search and read; 1 of them have no "
                                        "compiled module here, and an import of one of those fails")
    assert libraries.status_line({**s, "compiled": 3}).endswith("search and read, every one compiled")
    # a list of the theorems kept beside a library's files is searched and read, and is not a module to compile
    kit = libraries.definition("mechlib-plus")
    for rel, text in {"MechLib/Margins.lean": "theorem lt_of_margin : True := trivial", "MechLib/INDEX.md": "- `lt_of_margin`: ..."}.items():
        (project / rel).parent.mkdir(parents=True, exist_ok=True)
        (project / rel).write_text(text)
    built = project / ".lake" / "build" / "lib" / "lean" / "MechLib" / "Margins.olean"
    built.parent.mkdir(parents=True, exist_ok=True)
    built.write_bytes(b"")
    libraries._FILES.clear()
    k = libraries.status(kit, project)
    assert (k["files"], k["modules"], k["compiled"], k["revision"]) == (2, 1, 1, None)
    assert libraries.status_line(k) == "MechLib: 2 source files the agent can search and read, every one compiled"
    assert libraries.served([kit], project, "MechLib/INDEX.md") == project / "MechLib" / "INDEX.md"
    assert libraries.served([kit], project, "CompactCheck/Spec.lean") is None and libraries.served([kit], project, "MechLib.lean") is None
    assert libraries.check([lib], project) == [s] and libraries.check([], project) == []
    empty = fake_project(tmp_path / "other")
    libraries._FILES.clear()
    with pytest.raises(libraries.LibraryError, match="the Lean project has no source of it under .lake/packages/mathlib/Mathlib/"):
        libraries.check([lib], empty)


# the agent's two tools -----------------------------------------------------------------------------
def test_the_two_tools_reach_mathlib_in_a_run_that_offers_it(tmp_path, stand_in_surface):
    project = stand_in(tmp_path)
    s = _session(tmp_path, project, libraries=["mathlib"])
    assert [lib["name"] for lib in s.libraries()] == ["mathlib"] and list(s.tools) == list(Session.TOOLS)  # the same five tools
    props = s.tools["search_library"]["schema"]["properties"]
    assert props["library"]["enum"] == ["mathlib"] and "under" in props and s.tools["search_library"]["schema"]["required"] == ["query"]
    assert 'Mathlib (library "mathlib", paths Mathlib/...)' in s.tools["search_library"]["description"]
    assert "Mathlib/..." in s.tools["read_file"]["description"] and s.tools is s.tools
    out = s.call("search_library", {"query": "le_sup_of_le_left", "library": "mathlib"})
    assert out["library"] == "mathlib" and (out["matches"], out["total"], out["declarations"], out["truncated"]) == (3, 3, 1, False)
    assert out["text"].splitlines()[0] == "Mathlib/Order/Lattice.lean:9: theorem le_sup_of_le_left (h : c ≤ a) : c ≤ a ⊔ b :="
    one = s.call("search_library", {"query": "le_sup_of_le_left", "library": "mathlib", "max_results": 1})
    assert one["truncated"] and one["note"].startswith("3 lines match; 1 are shown, declarations first.")
    assert s.call("search_library", {"query": "lemma", "library": "mathlib", "under": "Mathlib/Analysis"})["text"] == "(no match)"
    # and the file a search names is read by that path
    read = s.call("read_file", {"path": "Mathlib/Order/Lattice.lean", "start": 8, "lines": 3})
    assert read["text"].splitlines() == ["8: /-- The join is above its left argument. -/",
                                         "9: theorem le_sup_of_le_left (h : c ≤ a) : c ≤ a ⊔ b :=", "10:   le_trans h le_sup_left"]
    # without `library` the search is the run's own files, as it always was: Mathlib is not among them
    own = s.call("search_library", {"query": "le_sup_of_le_left|spec"})
    assert "library" not in own and "total" not in own and "Mathlib" not in own["text"] and "CompactCheck/Spec.lean:1: -- spec" in own["text"]
    for args, why in (({"query": "x", "library": "lean"}, "no library 'lean' in this run: mathlib"),
                      ({"query": "x", "under": "Mathlib/Order"}, "under goes with library"),
                      ({"query": "x", "library": "mathlib", "under": "CompactCheck"}, "under must start with Mathlib/"),
                      ({"query": "(", "library": "mathlib"}, "not a regular expression")):
        with pytest.raises(ToolError, match=why):
            s.call("search_library", args)
    # nothing beside the library is read through it: not the Lean project's own files, not the package's other folders
    for path in ("Mathlib/../../../Rules/Hidden.lean", "Mathlib/Order/notes.md", "Mathlib/Order/Missing.lean"):
        with pytest.raises(ToolError, match="no file .* in the libraries this run offers"):
            s.call("read_file", {"path": path})
    for path in ("Rules/Hidden.lean", "MathlibTest/secret.lean", ".lake/packages/mathlib/Mathlib/Order/Lattice.lean"):
        with pytest.raises(ToolError, match=r"path must be .*; or a file of Mathlib \(Mathlib/\.\.\.\)"):
            s.call("read_file", {"path": path})
    # the calls are in the session's log, as every call is; no budget is charged
    log = [json.loads(line) for line in (s.path / "tools.jsonl").read_text().splitlines()]
    first = log[0]
    assert first["tool"] == "search_library" and first["args"]["library"] == "mathlib" and first["outcome"] == {"library": "mathlib", "matches": 3, "total": 3}
    assert s.state["used"] == {"lean_check": 0, "submit_candidate": 0, "run_python": 0}


def test_a_run_that_offers_no_library_has_the_tools_it_always_had(tmp_path, stand_in_surface):
    project = stand_in(tmp_path)
    s = _session(tmp_path, project)
    assert s.libraries() == [] and "libraries" not in s.state and s.tools is Session.TOOLS
    with pytest.raises(ToolError, match=r"search_library does not take \['library'\]"):
        s.call("search_library", {"query": "le_sup_of_le_left", "library": "mathlib"})
    with pytest.raises(ToolError, match="path must be a module of your workspace"):
        s.call("read_file", {"path": "Mathlib/Order/Lattice.lean"})
    assert "Mathlib" not in s.call("search_library", {"query": "le_sup_of_le_left"})["text"]
    # a session of a run made before there were libraries (its record has none) reads the same
    old = Session(s.path)
    old.state.pop("libraries", None)
    assert old.libraries() == [] and old.tools is Session.TOOLS


def test_the_prompt_says_what_the_tools_reach_only_in_a_run_that_offers_a_library(tmp_path, stand_in_surface):
    project = stand_in(tmp_path)
    with_it, without = merge(_cfg(tmp_path, project, libraries=["mathlib"])), merge(_cfg(tmp_path, project))
    shown = surfaces.of_run(without)
    plain = prompt.tools_text(shown, without["open_lane"])
    text = prompt.tools_text(shown, with_it["open_lane"])
    assert "Mathlib" not in plain and "library" not in plain.split("- read_file")[0].split("- search_library")[1]
    assert text.startswith(plain[:plain.index("- search_library")])
    flat = " ".join(text.split())
    assert 'With `library`, the search is of a whole library of general mathematics that this run offers instead: Mathlib' in flat
    assert ('- Mathlib: search_library with library "mathlib" searches every file of it (lines that declare a theorem, lemma or '
            'definition come first, with their statement), and read_file reads any file of it by the path a search shows '
            '(Mathlib/...).') in flat
    assert "A search or a read of one is no compile and uses up none of your budgets." in flat
    assert "Mathlib/Order/Lattice.lean is `import Mathlib.Order.Lattice`" in flat


def test_what_a_library_adds_to_the_prompt_matches_nothing_the_surfaces_forbid():
    """The sentences the pipeline writes about a library (in the prompt and in the tools' descriptions) are held to
    the surfaces' forbidden expressions, as everything the pipeline shows is. What the library itself says is not:
    it is general mathematics, the same for every network."""
    libs = [libraries.definition(name) for name in libraries.known()]
    table = libraries.extend_tools(Session.TOOLS, libs)
    added = libraries.describe(libs) + "\n" + json.dumps({name: table[name] for name in ("search_library", "read_file")})
    for name in ("minimal", "minimal-real", "maximum"):
        assert surfaces.matches(added, surfaces.definition(name)["forbidden"]) == [], name


# two views of MechLib: mechlib leaves out sixteen files, mechlib-plus is all of it ------------------------
# the three with the shortcuts of Gross et al. 2024, the eight with the cones and the five with the top values,
# ranks and sorted values of exchangeable numbers
LEFT_OUT = ["MechLib/ConeBounds.lean", "MechLib/GaussianCaps.lean", "MechLib/GaussianCones.lean", "MechLib/GaussianOrthants.lean",
            "MechLib/GaussianRadius.lean",
            "MechLib/Homogeneous.lean", "MechLib/MeanDiff.lean", "MechLib/OrderStatistics.lean",
            "MechLib/RankIntervals.lean", "MechLib/Rearrange.lean", "MechLib/RowSpread.lean",
            "MechLib/SimplicialCones.lean", "MechLib/SortedLaw.lean", "MechLib/SortedValues.lean",
            "MechLib/TopValues.lean", "MechLib/WedgeMoments.lean"]
INDEX = """# MechLib: general theorems

Import one with `import MechLib.<File>`.

19 declarations in 18 files.

## `MechLib/ConeBounds.lean`: Bounds from rays

- `ray_bound`: `: True`

## `MechLib/GaussianCaps.lean`: Caps

- `cap_in_cone`: `: True`

## `MechLib/GaussianCones.lean`: Wedges

- `wedge_prob`: `: True`

## `MechLib/GaussianOrthants.lean`: Orthants

- `orthant_prod`: `: True`

## `MechLib/GaussianRadius.lean`: The radius

- `radius_cone`: `: True`

## `MechLib/Homogeneous.lean`: Cones

- `cone_of_homogeneous`: `: True`

## `MechLib/Margins.lean`: Margins

- `lt_of_margin`: `: True`

## `MechLib/MeanDiff.lean`: One variable at a time

- `le_add_of_summary`: `: True`
- `mean_diff_bound`: `: True`

## `MechLib/OrderStatistics.lean`: The top two

- `top_two_prob`: `: True`

## `MechLib/RankIntervals.lean`: Ranks in intervals

- `rank_box`: `: True`

## `MechLib/Rearrange.lean`: Which arrangement is largest

- `sum_mul_swap_sub`: `: True`

## `MechLib/RowSpread.lean`: The spread of a row

- `sum_mul_sub_le_sum_abs_mul`: `: True`

## `MechLib/SimplicialCones.lean`: Cones from their rays

- `fan_prob`: `: True`

## `MechLib/Softmax.lean`: Softmax

- `softmax_pos`: `: True`

## `MechLib/SortedLaw.lean`: The law of sorted values

- `sorted_law`: `: True`

## `MechLib/SortedValues.lean`: Sorted values

- `sorted_lip`: `: True`

## `MechLib/TopValues.lean`: The top values

- `top_values_law`: `: True`

## `MechLib/WedgeMoments.lean`: Wedges

- `wedge_moment`: `: True`
"""


def mechlib_stand_in(project: Path) -> Path:
    """A MechLib of nineteen files in a stand-in Lean project, with its index: sixteen of the files are the ones mechlib
    leaves out, and each of them declares what the index lists for it."""
    files = {"MechLib/Basic.lean": "import Mathlib.Order.Basic\n\ntheorem basic_fact : True := trivial\n",
             "MechLib/Margins.lean": "import MechLib.Basic\n\ntheorem lt_of_margin : True := trivial\n",
             "MechLib/Softmax.lean": "import MechLib.Basic\n\ntheorem softmax_pos : True := trivial\n",
             "MechLib/MeanDiff.lean": "import MechLib.Basic\n\ntheorem le_add_of_summary : True := trivial\n"
                                      "theorem mean_diff_bound : True := trivial\n",
             "MechLib/Rearrange.lean": "import MechLib.Basic\n\ntheorem sum_mul_swap_sub : True := trivial\n",
             "MechLib/RowSpread.lean": "import MechLib.Basic\n\ntheorem sum_mul_sub_le_sum_abs_mul : True := trivial\n",
             "MechLib/Homogeneous.lean": "import MechLib.Basic\n\ntheorem cone_of_homogeneous : True := trivial\n",
             "MechLib/GaussianCones.lean": "import MechLib.Homogeneous\n\ntheorem wedge_prob : True := trivial\n",
             "MechLib/OrderStatistics.lean": "import MechLib.Basic\n\ntheorem top_two_prob : True := trivial\n",
             "MechLib/GaussianCaps.lean": "import MechLib.Homogeneous\n\ntheorem cap_in_cone : True := trivial\n",
             "MechLib/GaussianOrthants.lean": "import MechLib.GaussianCones\n\ntheorem orthant_prod : True := trivial\n",
             "MechLib/SimplicialCones.lean": "import MechLib.GaussianCones\n\ntheorem fan_prob : True := trivial\n",
             "MechLib/TopValues.lean": "import MechLib.OrderStatistics\n\ntheorem top_values_law : True := trivial\n",
             "MechLib/ConeBounds.lean": "import MechLib.Basic\n\ntheorem ray_bound : True := trivial\n",
             "MechLib/SortedValues.lean": "import MechLib.Basic\n\ntheorem sorted_lip : True := trivial\n",
             "MechLib/GaussianRadius.lean": "import MechLib.Basic\n\ntheorem radius_cone : True := trivial\n",
             "MechLib/SortedLaw.lean": "import MechLib.Basic\n\ntheorem sorted_law : True := trivial\n",
             "MechLib/RankIntervals.lean": "import MechLib.Basic\n\ntheorem rank_box : True := trivial\n",
             "MechLib/WedgeMoments.lean": "import MechLib.Basic\n\ntheorem wedge_moment : True := trivial\n",
             "MechLib/INDEX.md": INDEX, "MechLib.lean": "import MechLib.Margins\nimport MechLib.MeanDiff\n"}
    for rel, text in files.items():
        (project / rel).parent.mkdir(parents=True, exist_ok=True)
        (project / rel).write_text(text)
    libraries._FILES.clear()
    return project


def test_mechlib_and_mechlib_plus_are_two_views_of_the_same_files():
    base, plus = libraries.definition("mechlib"), libraries.definition("mechlib-plus")
    assert base["exclude"] == LEFT_OUT and plus["exclude"] == [] and base["index"] == plus["index"] == "MechLib/INDEX.md"
    assert base["imports"] == plus["imports"] == "offered" and libraries.definition("mathlib")["imports"] == "always"
    # what the agent reads of them is the same: the title, the note, the namespace
    assert {k: base[k] for k in ("title", "note", "namespace", "root", "prefix")} == {k: plus[k] for k in ("title", "note", "namespace", "root", "prefix")}
    assert libraries.same_files(base, plus) and not libraries.same_files(base, libraries.definition("mathlib"))
    assert libraries.guarded_roots() == {"MechLib": ["mechlib", "mechlib-plus"]}
    assert libraries.module_of("MechLib/Margins.lean") == "MechLib.Margins" and libraries.module_of("MechLib/INDEX.md") is None


def test_a_library_file_says_what_it_leaves_out_and_is_refused_when_that_is_not_a_file_of_it(tmp_path, monkeypatch):
    monkeypatch.setattr(libraries, "LIB_DIR", tmp_path)
    (tmp_path / "kit").mkdir()
    head = "title: Kit\nroot: .\nprefix: Kit/\nsuffixes: [.lean, .md]\n"
    for extra, why in (("exclude: [Other/A.lean]\n", "exclude names files of it"), ("exclude: [Kit/A.olean]\n", "exclude names files of it"),
                       ("exclude: Kit/A.lean\n", "exclude is a list"), ("exclude: [../Kit/A.lean]\n", "without '..'"),
                       ("index: Kit/A.lean\nexclude: [Kit/A.lean]\n", "its index cannot be a file it leaves out"),
                       ("imports: sometimes\n", "imports is `offered`")):
        (tmp_path / "kit" / "LIBRARY.yaml").write_text(head + extra)
        with pytest.raises(libraries.LibraryError, match=why):
            libraries.definition("kit")
    (tmp_path / "kit" / "LIBRARY.yaml").write_text(head + "exclude: [Kit/B.lean, Kit/A.lean, Kit/A.lean]\nindex: Kit/I.md\n")
    kit = libraries.definition("kit")
    assert (kit["exclude"], kit["index"], kit["imports"]) == (["Kit/A.lean", "Kit/B.lean"], "Kit/I.md", "always")


def test_mechlib_leaves_out_its_sixteen_files_from_the_listing_the_search_the_reads_and_the_index(tmp_path):
    project = mechlib_stand_in(fake_project(tmp_path))
    base, plus = libraries.definition("mechlib"), libraries.definition("mechlib-plus")
    assert [rel for rel, _ in libraries.files(base, project)] == ["MechLib/Basic.lean", "MechLib/INDEX.md", "MechLib/Margins.lean",
                                                                  "MechLib/Softmax.lean"]
    assert len(libraries.files(plus, project)) == 20
    # no spelling of a left-out file reaches it; mechlib-plus serves it by its own path only
    for path in LEFT_OUT + ["MechLib/./MeanDiff.lean", "MechLib//MeanDiff.lean", "MechLib/meandiff.lean", "MechLib/MEANDIFF.lean"]:
        assert libraries.served([base], project, path) is None and libraries.served_text([base], project, path) is None, path
    assert libraries.served([plus], project, "MechLib/MeanDiff.lean") == project / "MechLib" / "MeanDiff.lean"
    assert libraries.served([plus], project, "MechLib/./MeanDiff.lean") is None
    # the index without their sections, the count of what it lists counted again; the whole index in mechlib-plus
    index = libraries.served_text([base], project, "MechLib/INDEX.md")
    assert "2 declarations in 2 files." in index and "19 declarations" not in index
    assert [line for line in index.splitlines() if line.startswith("## ")] == ["## `MechLib/Margins.lean`: Margins",
                                                                              "## `MechLib/Softmax.lean`: Softmax"]
    for name in ("MeanDiff", "Rearrange", "RowSpread", "Homogeneous", "GaussianCones", "OrderStatistics", "GaussianCaps",
                 "GaussianOrthants", "SimplicialCones", "TopValues", "ConeBounds", "SortedValues", "GaussianRadius",
                 "SortedLaw", "RankIntervals", "WedgeMoments", "le_add_of_summary",
                 "mean_diff_bound",
                 "sum_mul_swap_sub",
                 "sum_mul_sub_le_sum_abs_mul", "cone_of_homogeneous", "wedge_prob", "top_two_prob", "cap_in_cone",
                 "orthant_prod", "fan_prob", "top_values_law", "ray_bound", "sorted_lip", "radius_cone",
                 "sorted_law", "rank_box", "wedge_moment"):
        assert name not in index, name
    assert index.startswith("# MechLib: general theorems\n\nImport one with") and index.endswith("- `softmax_pos`: `: True`\n")
    assert libraries.served_text([plus], project, "MechLib/INDEX.md") == INDEX
    # a search finds nothing of them, in their files or in the index; in mechlib-plus it finds both
    rx = re.compile("le_add_of_summary|sum_mul_swap_sub|sum_mul_sub_le_sum_abs_mul|MeanDiff|RowSpread|Rearrange")
    assert libraries.search(base, project, rx, 20)["total"] == 0
    found = libraries.search(plus, project, rx, 20)
    assert found["declarations"] == 3 and found["total"] == 9
    assert libraries.search(base, project, re.compile("lt_of_margin|softmax_pos"), 20)["total"] == 4


def test_a_run_offering_mechlib_starts_only_where_the_files_it_leaves_out_are_there_and_stay_apart(tmp_path):
    project = mechlib_stand_in(fake_project(tmp_path))
    base, plus = libraries.definition("mechlib"), libraries.definition("mechlib-plus")
    s = libraries.check([base], project)[0]
    assert (s["files"], s["modules"], s["left_out"]) == (4, 3, LEFT_OUT)
    assert libraries.status_line(s).startswith("MechLib: 4 source files the agent can search and read (as mechlib, which leaves out "
                                               "MechLib/ConeBounds.lean, MechLib/GaussianCaps.lean, MechLib/GaussianCones.lean, "
                                               "MechLib/GaussianOrthants.lean, MechLib/GaussianRadius.lean, MechLib/Homogeneous.lean, "
                                               "MechLib/MeanDiff.lean, MechLib/OrderStatistics.lean, MechLib/RankIntervals.lean, "
                                               "MechLib/Rearrange.lean, "
                                               "MechLib/RowSpread.lean, MechLib/SimplicialCones.lean, "
                                               "MechLib/SortedLaw.lean, MechLib/SortedValues.lean, MechLib/TopValues.lean, "
                                               "MechLib/WedgeMoments.lean)")
    assert libraries.check([plus], project)[0]["left_out"] == []
    with pytest.raises(libraries.LibraryError, match="two views of the same files: offer one"):
        libraries.check([base, plus], project)
    # a file it leaves out is gone (renamed, say): the library file must be brought up to date first
    (project / "MechLib" / "RowSpread.lean").rename(project / "MechLib" / "Spread.lean")
    libraries._FILES.clear()
    with pytest.raises(libraries.LibraryError, match="leaves out MechLib/RowSpread.lean, which the Lean project does not have"):
        libraries.check([base], project)
    (project / "MechLib" / "Spread.lean").rename(project / "MechLib" / "RowSpread.lean")
    # a file it serves imports one it leaves out: the left-out theorems would come along with every import of it
    (project / "MechLib" / "Margins.lean").write_text("import MechLib.Basic\nimport MechLib.MeanDiff\n\ntheorem lt_of_margin : True := trivial\n")
    libraries._FILES.clear()
    with pytest.raises(libraries.LibraryError, match="serves MechLib/Margins.lean, which imports MechLib.MeanDiff"):
        libraries.check([base], project)
    assert libraries.check([plus], project)  # nothing is left out there


def test_a_proof_imports_a_mechlib_file_only_where_the_run_offers_it(tmp_path, stand_in_surface):
    project = mechlib_stand_in(stand_in(tmp_path))
    mathlib, base, plus = (libraries.definition(n) for n in ("mathlib", "mechlib", "mechlib-plus"))
    assert libraries.importable([mathlib, base], project) == {"MechLib.Basic", "MechLib.Margins", "MechLib.Softmax"}
    assert libraries.importable([mathlib, plus], project) == {"MechLib.Basic", "MechLib.Margins", "MechLib.Softmax", "MechLib.MeanDiff",
                                                              "MechLib.Rearrange", "MechLib.RowSpread", "MechLib.Homogeneous",
                                                              "MechLib.GaussianCones", "MechLib.OrderStatistics",
                                                              "MechLib.GaussianCaps", "MechLib.GaussianOrthants",
                                                              "MechLib.SimplicialCones", "MechLib.TopValues",
                                                              "MechLib.ConeBounds", "MechLib.SortedValues",
                                                              "MechLib.GaussianRadius", "MechLib.SortedLaw",
                                                              "MechLib.RankIntervals", "MechLib.WedgeMoments"}
    for name, only_mathlib, with_base, with_plus in (
            ("MechLib.Margins", "is not importable in this run", None, None),
            ("MechLib.MeanDiff", "is not importable in this run", "is not a module of MechLib as this run offers it", None),
            ("MechLib", "is not importable in this run", "would import the whole of MechLib", "would import the whole of MechLib"),
            ("MechLib.Missing", "is not importable in this run", "is not a module of MechLib", "is not a module of MechLib"),
            ("Mathlib.Order.Lattice", None, None, None), ("CompactCheck.Spec", None, None, None), ("MechLibrary.A", None, None, None)):
        for libs, want in (([mathlib], only_mathlib), ([mathlib, base], with_base), ([mathlib, plus], with_plus)):
            got = libraries.refused_import(libs, project, name)
            assert (got is None) if want is None else (got is not None and got.startswith(want)), (name, [lib["name"] for lib in libs], got)
    # nothing the refusal says names a file the run leaves out, beyond the name the agent wrote
    said = libraries.refused_import([mathlib, base], project, "MechLib.Margins2")
    assert all(n not in said for n in ("MeanDiff", "Rearrange", "RowSpread", "Homogeneous", "GaussianCones", "OrderStatistics",
                                       "GaussianCaps", "GaussianOrthants", "SimplicialCones", "TopValues", "ConeBounds",
                                       "SortedValues", "GaussianRadius", "SortedLaw", "RankIntervals", "WedgeMoments",
                                       "plus"))
    # a run names one view: the setting is refused before the run starts
    with pytest.raises(RunConfigError, match="names mechlib and mechlib-plus, two views of the same files: name one"):
        merge(_cfg(tmp_path, project, libraries=["mathlib", "mechlib", "mechlib-plus"]))


def _compiles(calls: list):
    def service(self, args, timeout_s):
        calls.append(args[0])
        return {"ok": True, "messages": ""}
    return service


def test_the_session_refuses_an_import_of_a_left_out_file_before_anything_is_compiled_or_spent(tmp_path, stand_in_surface, monkeypatch):
    project = mechlib_stand_in(stand_in(tmp_path))
    calls = []
    monkeypatch.setattr(Session, "_service", _compiles(calls))
    s = _session(tmp_path, project, libraries=["mathlib", "mechlib"])
    ok = s.call("lean_check", {"path": "Candidate/A.lean", "network": NET, "claimed_count": 0,
                               "source": "import MechLib.Margins\nimport Mathlib.Order.Lattice\n\ntheorem t : True := trivial\n"})
    assert ok["ok"] and calls == ["compile"] and s.state["used"]["lean_check"] == 1
    for imported, why in (("MechLib.MeanDiff", "which is not a module of MechLib as this run offers it"),
                          ("MechLib", "which would import the whole of MechLib")):
        source = f"-- a draft\nimport MechLib.Margins\nimport {imported}\n\ntheorem u : True := trivial\n"
        with pytest.raises(ToolError, match=rf"Candidate/B.lean imports {imported}, {why}.*Candidate/B.lean is saved, not compiled"):
            s.call("lean_check", {"path": "Candidate/B.lean", "network": NET, "claimed_count": 0, "source": source})
        assert (s.workspace / "Candidate" / "B.lean").read_text() == source  # kept, as every source is
    assert calls == ["compile"] and s.state["used"]["lean_check"] == 1  # neither compiled nor charged
    # mended by an edit, it compiles
    fixed = s.call("lean_check", {"path": "Candidate/B.lean", "network": NET, "claimed_count": 0,
                                  "edits": [{"old": "import MechLib\n", "new": ""}]})
    assert fixed["ok"] and calls == ["compile", "compile"]
    # a submission carries every module it imports: one of them importing a left-out file stops it before the service
    (s.workspace / "Candidate" / "C.lean").write_text("import MechLib.RowSpread\n\ntheorem v : True := trivial\n")
    (s.workspace / "Candidate" / "D.lean").write_text("import Candidate.C\n\ntheorem w : True := trivial\n")
    with pytest.raises(ToolError, match="Candidate/C.lean imports MechLib.RowSpread, which is not a module of MechLib as this run "
                                        "offers it.*Nothing was submitted"):
        s.call("submit_candidate", {"network": NET, "claimed_count": 0, "theorem": "Candidate.D.w", "modules": ["Candidate/D.lean"]})
    assert calls == ["compile", "compile"] and s.state["used"]["submit_candidate"] == 0 and not (s.path / "submissions").exists()
    # what the agent reads: the index without the left-out sections, and no file of them
    index = s.call("read_file", {"path": "MechLib/INDEX.md"})
    assert "2 declarations in 2 files." in index["text"] and "MeanDiff" not in index["text"]
    with pytest.raises(ToolError, match="no file MechLib/MeanDiff.lean in the libraries this run offers"):
        s.call("read_file", {"path": "MechLib/MeanDiff.lean"})
    assert s.call("search_library", {"query": "le_add_of_summary", "library": "mechlib"})["text"] == "(no match)"
    # with mechlib-plus the same import compiles, and a run that offers no MechLib refuses every MechLib import
    plus = _session(tmp_path, project, name="plus", libraries=["mathlib", "mechlib-plus"])
    assert plus.call("lean_check", {"path": "Candidate/B.lean", "network": NET, "claimed_count": 0,
                                    "source": "import MechLib.MeanDiff\n\ntheorem u : True := trivial\n"})["ok"]
    none = _session(tmp_path, project, name="none", libraries=["mathlib"])
    with pytest.raises(ToolError, match="imports MechLib.Margins, which is not importable in this run: it offers no library"):
        none.call("lean_check", {"path": "Candidate/B.lean", "network": NET, "claimed_count": 0,
                                 "source": "import MechLib.Margins\n\ntheorem u : True := trivial\n"})
    assert none.call("lean_check", {"path": "Candidate/E.lean", "network": NET, "claimed_count": 0,
                                    "source": "import Mathlib.Order.Lattice\n\ntheorem u : True := trivial\n"})["ok"]


# the Mathlib of the Lean project ---------------------------------------------------------------------
needs_mathlib =pytest.mark.skipif(PROJECT is None or not (PROJECT / ".lake" / "packages" / "mathlib" / "Mathlib").is_dir(),
                                   reason="needs the Lean project with Mathlib's source")


@needs_mathlib
def test_the_real_mathlib_is_searched_whole_in_seconds_and_read_by_the_path_a_search_shows(tmp_path, stand_in_surface):
    """On Mathlib as the Lean project has it: a theorem by its name, a theorem by what it says, the name this
    version has for one an agent remembered under an older name (rnn-2nd-argmax3-real-ptl-1 wrote `le_or_lt`
    three times; here it is `le_or_gt`), and the file read."""
    import time

    libraries._FILES.clear()
    s = _session(tmp_path, fake_project(tmp_path), libraries=["mathlib"])
    s.lean_project = PROJECT  # the stand-in project's tools, the real project's Mathlib
    lib = s.libraries()[0]
    status = libraries.status(lib, PROJECT)
    assert status["files"] > 5000 and status["revision"] and 0 < status["compiled"] <= status["files"]
    t0 = time.monotonic()
    gersh = s.call("search_library", {"query": "eigenvalue_mem_ball", "library": "mathlib", "max_results": 5})
    assert gersh["files_searched"] == status["files"] and time.monotonic() - t0 < 60
    first = gersh["text"].splitlines()[0]
    assert first.startswith("Mathlib/LinearAlgebra/Matrix/Gershgorin.lean:") and "theorem eigenvalue_mem_ball" in first
    assert "Metric.closedBall (A k k)" in first  # the statement, though it is on the lines after the name
    line = int(first.split(":")[1])
    read = s.call("read_file", {"path": "Mathlib/LinearAlgebra/Matrix/Gershgorin.lean", "start": line, "lines": 2})
    assert read["text"].startswith(f"{line}: theorem eigenvalue_mem_ball")
    renamed = s.call("search_library", {"query": r"(lemma|theorem) le_or_(lt|gt)\b", "library": "mathlib", "under": "Mathlib/Order"})
    assert "lemma le_or_gt (a b : α) : a ≤ b ∨ b < a" in renamed["text"] and " le_or_lt " not in renamed["text"]
    by_statement = s.call("search_library", {"query": r"ConvexOn.*convexHull", "library": "mathlib", "under": "Mathlib/Analysis/Convex"})
    assert "ConvexOn.exists_ge_of_mem_convexHull" in by_statement["text"] and "∃ y ∈ t, f x ≤ f y" in by_statement["text"]
    # nothing about the networks' own rules is in reach through it
    assert s.call("search_library", {"query": "CompactCheck|rcell", "library": "mathlib"})["total"] == 0


needs_mechlib = pytest.mark.skipif(PROJECT is None or not (PROJECT / "MechLib" / "Softmax.lean").is_file(),
                                   reason="needs the Lean project with its library of general theorems (policy v22)")


@needs_mechlib
def test_the_projects_own_library_of_general_theorems_is_searched_and_read(tmp_path, stand_in_surface):
    """MechLib as the Lean project has it: the bound on a softmax weight from a gap between scores is found by
    what it says, its list of theorems is read, and nothing of the project's own side is in it."""
    libraries._FILES.clear()
    s = _session(tmp_path, fake_project(tmp_path), libraries=["mathlib", "mechlib-plus"])
    s.lean_project = PROJECT
    assert [lib["name"] for lib in s.libraries()] == ["mathlib", "mechlib-plus"]
    assert s.tools["search_library"]["schema"]["properties"]["library"]["enum"] == ["mathlib", "mechlib-plus"]
    found = s.call("search_library", {"query": r"softmax .*≥|≤ softmax", "library": "mechlib-plus"})
    assert "MechLib/Softmax.lean" in found["text"] and "theorem softmax_ge_of_gap" in found["text"]
    assert "1 / (1 + ((s.card : ℝ) - 1) * Real.exp (-g)) ≤ softmax s z i" in found["text"]
    index = s.call("read_file", {"path": "MechLib/INDEX.md", "lines": 400})
    assert "# MechLib: general theorems" in index["text"] and index["total_lines"] > 150
    for name in ("le_add_of_summary", "sum_mul_sub_le_sum_abs_mul", "sum_mul_swap_sub", "relu_le_chord", "sum_sq_mulVec_le_of_gram"):
        hit = s.call("search_library", {"query": rf"theorem {name}\b", "library": "mechlib-plus"})
        assert hit["declarations"] == 1, name
    assert s.call("search_library", {"query": r"CompactCheck|Protected\.|numCorrect", "library": "mechlib-plus"})["total"] == 0
    status = libraries.status(s.libraries()[1], PROJECT)
    assert status["modules"] >= 14 and status["files"] == status["modules"] + 1


@needs_mechlib
def test_the_real_mechlib_without_its_eight_left_out_files(tmp_path, stand_in_surface):
    """MechLib as the Lean project has it, through mechlib: the eight files are there and apart (the run would
    start), the index lists the rest and counts it, and their theorems are found nowhere; mechlib-plus finds them."""
    libraries._FILES.clear()
    s = _session(tmp_path, fake_project(tmp_path), libraries=["mathlib", "mechlib"])
    s.lean_project = PROJECT
    base, plus = s.libraries()[1], libraries.definition("mechlib-plus")
    assert libraries.check([base], PROJECT)[0]["files"] == libraries.check([plus], PROJECT)[0]["files"] - len(LEFT_OUT)
    index = s.call("read_file", {"path": "MechLib/INDEX.md", "lines": 400})["text"]
    whole = (PROJECT / "MechLib" / "INDEX.md").read_text()
    counts = re.search(r"(\d+) declarations in (\d+) files\.", index)
    sections = [rel for rel in re.findall(r"^## `([^`]+)`", whole, re.M) if rel not in LEFT_OUT]
    entries = sum(1 for line in libraries.text(base, "MechLib/INDEX.md", PROJECT / "MechLib" / "INDEX.md").splitlines() if line.startswith("- `"))
    assert (int(counts.group(1)), int(counts.group(2))) == (entries, len(sections)) and len(sections) >= 13
    for rel in LEFT_OUT:
        assert rel not in index
    for name in ("le_add_of_summary", "sum_mul_sub_le_sum_abs_mul", "sum_mul_swap_sub", "isPosCone_setOf_eq",
                 "stdGaussianPi_real_wedge", "stdGaussianPi_isTopTwo", "sum_mul_pos_of_mem_cap",
                 "stdGaussianPi_real_prod_le_forall", "integral_relu_mul_relu_stdGaussianPi",
                 "stdGaussianPi_cone_eq_volume_div", "le_stdGaussianPi_real_three_rat",
                 "integral_relu_mul_relu_stdGaussianPi_mem",
                 "pairwise_disjoint_fan", "pi_isTopValues_lintegral", "relu_sum_le",
                 "abs_sorted_sub_le", "setLIntegral_cone_comp_sum_sq", "pi_sorted_le_eq",
                 "pi_above_ge", "lintegral_sq_prod_sector"):  # one of each left-out file, and new ones
        assert s.call("search_library", {"query": rf"\b{name}\b", "library": "mechlib"})["text"] == "(no match)", name
        assert libraries.search(plus, PROJECT, re.compile(rf"theorem {name}\b"), 5)["declarations"] == 1, name
    for name in ("relu_le_chord", "sum_sq_mulVec_le_of_gram", "softmax_ge_of_gap", "cantelli",
                 "stdGaussianPi_real_sum_mul_le", "one_sub_sum_le_measureReal", "integral_relu_gaussianReal",
                 "stdGaussianPi_real_abs_sub_le", "le_arcsin_of_poly_le", "normalCdf_le_taylor",
                 "stdGaussianPi_real_sum_sq_ge_le", "mul_normalPdf_div_le_one_sub_normalCdf",
                 "stdGaussianPi_real_abs_le_mul_norm_le", "integral_mul_integral_le_integral_mul",
                 "gaussianReal_prod_sq_add_sq_le", "normalCdf_sub_le_mul_normalPdf",
                 "gaussianReal_real_abs_add_le_anti", "volume_sum_sq_le",
                 "integral_exp_mul_sub_integral_le_of_lipschitz", "sum_mul_le_of_dual_box",
                 "forall_pos_iff_of_comb", "card_filter_eq_sum_card_image",
                 "measure_eq_factorial_mul_measure_inter_strictMono", "le_arcsin_of_cert",
                 "div_four_pi_ge", "div_le_measureReal_pos_of_moments", "sum_sq_layerNorm_sub_le",
                 "abs_softmaxAverage_sub_le", "sum_sq_mulVec_le_of_ldl", "pairDot_rope",
                 "sum_sq_conv1_le", "variance_le_of_lipschitz",
                 "stdGaussianMatrix_real_le_sum_sq_mulVec_le", "sq_sum_abs_sub_le_two_mul_kl",
                 "le_arcsin_of_arcsinBound", "pi_setOf_split", "sum_le_setLIntegral_Ioc_of_monotoneOn",
                 "kl_softmax_le", "lintegral_le_sum_mul_of_le_on", "prod_le_pi_steps", "dist_stack_le",
                 "abs_rnn_sub_le", "sum_mul_log_le_sum_crossEntropy", "pi_card_filter_eq",
                 "exists_relu_eq_zonotope", "abs_geluTanh_sub_le", "abs_flSum_sub_le",
                 "softmax_ge_of_abs_le", "sum_sq_layerNorm_sub_le_of_floor",
                 "abs_round_div_sub_le"):
        assert s.call("search_library", {"query": rf"theorem {name}\b", "library": "mechlib"})["declarations"] == 1, name



# what a proof uses of a library ------------------------------------------------------------------------
USES = """import MechLib.Softmax
import MechLib.ReLU

namespace Candidate.Uses

open MechLib

theorem a (x y : ℝ) : |relu x - relu y| ≤ |x - y| := abs_relu_sub_relu_le x y

noncomputable def twice (x : ℝ) : ℝ := relu x + relu x

theorem b (z : Fin 4 → ℝ) (i : Fin 4) (h : ∀ j, j ≠ i → z j ≤ z i - 3) :
    1 / (1 + (((Finset.univ : Finset (Fin 4)).card : ℝ) - 1) * Real.exp (-3)) ≤ softmax Finset.univ z i :=
  softmax_ge_of_gap (s := Finset.univ) (z := z) (Finset.mem_univ i) (g := 3) (fun j _ hj => h j hj)

theorem c (x : ℝ) : x ≤ x + 0 := by simp

end Candidate.Uses
"""


def test_a_library_says_its_namespace_and_only_such_a_library_has_its_use_recorded():
    mechlib, mathlib = libraries.definition("mechlib"), libraries.definition("mathlib")
    assert mechlib["namespace"] == "MechLib" and mathlib["namespace"] is None
    assert [lib["name"] for lib in libraries.recorded([mathlib, mechlib])] == ["mechlib"]
    assert libraries.uses([mathlib], Path("/nowhere"), Path("/nowhere")) is None  # nothing to record, nothing asked
    # the declaration behind a constant's name: without the namespace and what Lean adds for constants it makes
    for name, want in (("MechLib.relu_mono", "relu_mono"), ("MechLib.softmax._proof_1", "softmax"), ("MechLib.relu.eq_1", "relu"),
                       ("MechLib.mean.eq_def", "mean"), ("MechLib.Box.lo", "Box.lo"), ("MechLib.f.match_1", "f")):
        assert libraries._declaration(name, "MechLib") == want
    assert libraries.uses_summary({"libraries": {"mechlib": {"namespace": "MechLib", "declarations": [
        {"name": "relu", "file": "MechLib/ReLU.lean", "by": ["Candidate.A.t"]}]}}}) == {"mechlib": ["relu"]}
    assert libraries.uses_line({"mechlib": ["relu", "softmax_ge_of_gap"]}, [mechlib]) == "MechLib: `relu`, `softmax_ge_of_gap`"
    assert libraries.uses_line({"mechlib": []}, [mechlib]) == "MechLib: nothing" and libraries.uses_line(None) == ""
    assert "not known" in libraries.uses_line({"unknown": "Lean could not be asked: x"})


@pytest.mark.skipif(PROJECT is None or not (PROJECT / ".lake" / "build" / "lib" / "lean" / "MechLib" / "Softmax.olean").is_file(),
                    reason="the Lean project with a compiled MechLib is not there")
def test_lean_says_which_theorems_of_the_library_an_accepted_proof_uses(tmp_path):
    """A module with four declarations, compiled against the real MechLib: one cites a theorem about ReLU, one
    is a definition built on `relu`, one cites the softmax bound, one uses nothing of the library. Lean reads
    the compiled module and names the library's declarations each mentions; the answer is kept beside the
    receipt, by declaration, with the file that declares it."""
    import subprocess

    # the folders of an accepted submission, as the session and the service leave them (core.open_lane.inspect)
    submission, work = tmp_path / "submission", tmp_path / "work"
    ws = work / "submissions" / "r1"
    for d in (submission / "Candidate", ws / "Candidate", ws / "out" / "Candidate", work / "receipts"):
        d.mkdir(parents=True)
    (submission / "Candidate" / "Uses.lean").write_text(USES)
    (ws / "Candidate" / "Uses.lean").write_text(USES)
    r = subprocess.run(["lake", "env", "lean", "-R", str(ws), "-o", str(ws / "out" / "Candidate" / "Uses.olean"),
                        str(ws / "Candidate" / "Uses.lean")], cwd=PROJECT, capture_output=True, text=True, timeout=600)
    assert r.returncode == 0, r.stdout + r.stderr
    (submission / "manifest.json").write_text(json.dumps({"modules": ["Candidate/Uses.lean"]}))
    (submission / "receipt.json").write_text(json.dumps({"status": "accepted", "receipt_path": str(work / "receipts" / "r1.json"), "steps": []}))
    libs = [libraries.definition("mathlib"), libraries.definition("mechlib")]
    found = libraries.uses(libs, PROJECT, submission)
    assert set(found["libraries"]) == {"mechlib"}
    decls = {d["name"]: d for d in found["libraries"]["mechlib"]["declarations"]}
    assert set(decls) == {"abs_relu_sub_relu_le", "relu", "softmax", "softmax_ge_of_gap"}
    assert decls["abs_relu_sub_relu_le"] == {"name": "abs_relu_sub_relu_le", "file": "MechLib/ReLU.lean", "by": ["Candidate.Uses.a"]}
    assert decls["relu"]["by"] == ["Candidate.Uses.a", "Candidate.Uses.twice"] and decls["softmax_ge_of_gap"]["file"] == "MechLib/Softmax.lean"
    assert not any("Candidate.Uses.c" in d["by"] for d in decls.values())  # a proof by simp alone uses nothing of it
    assert json.loads((submission / libraries.USES_FILE).read_text()) == found
    assert libraries.uses_summary(found) == {"mechlib": ["abs_relu_sub_relu_le", "relu", "softmax", "softmax_ge_of_gap"]}
    # asked once: the kept answer is read again, also when Lean could no longer be asked
    assert libraries.uses(libs, Path("/nowhere"), submission) == found
    # a submission whose modules cannot be read: said, and not kept
    (tmp_path / "broken").mkdir()
    unknown = libraries.uses(libs, PROJECT, tmp_path / "broken")
    assert unknown["libraries"] == {} and "Lean could not be asked" in unknown["unknown"] and not (tmp_path / "broken" / libraries.USES_FILE).exists()
    assert libraries.uses_summary(unknown)["unknown"]
