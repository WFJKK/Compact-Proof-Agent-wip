"""Libraries of Lean source that a run lets its agent search and read, besides the files of its surface.

The surface (core/open_lane/surface.py) decides what the agent sees of the Lean project's own library, file by
file, because that library also holds rules written for these networks. A library here is another thing: a
package of general mathematics that the agent's proofs could always import, shown whole. Mathlib is the first.
It is the same for every run and every network, so showing it tells an agent nothing about its network.

A library is described by one file, core/open_lane/library/<name>/LIBRARY.yaml:

    title     the name the agent reads (Mathlib)
    root      its folder, relative to the Lean project (.lake/packages/mathlib)
    prefix    the folder under root that holds its source; the agent's paths start with it (Mathlib/)
    suffixes  the files that count ([.lean]; a library may add .md for a list of its theorems kept beside them)
    compiled  where the package's compiled modules are, relative to root (.lake/build/lib/lean); optional,
              for the check that every source file has a compiled module, without which an import of it fails
    package   its name in the Lean project's lake-manifest.json, for the revision a run records; optional
    note      a sentence or two for the agent
    namespace the Lean namespace its declarations are in, for the record of what a proof uses; optional
    exclude   files under prefix that this library leaves out: never searched or read, left out of its index,
              and not importable in a run that offers it; optional
    index     the file that lists its theorems in one section per file, each headed `## `<path>``: served
              without the sections of the files it leaves out, its count line counted again; optional
    imports   `offered`: a proof may import a module of it only in a run that offers it, and only a file the
              run's library serves (the session refuses any other import of such a module before Lean sees
              it); `always` (the default, Mathlib): its modules are importable in every run

A run names the libraries it offers (open_lane.libraries, a list of names); a run that names none has none, as
every run before 4 December 2026. Nothing in the pipeline's code names a library: adding one is adding a folder
with its file. Two libraries may be views of the same files (mechlib, the general theorems; mechlib-plus, those
and the files that carry the shortcuts of a published proof); a run offers at most one of them.

What the agent gets, through the two tools it already has (core/open_lane/session.py):

- search_library(query, library=<name>, under=<path>): the lines of the library's files that match a regular
  expression, the lines that declare something (theorem, lemma, def, ...) first and with the statement's
  following lines, then the rest; `total` says how many lines matched in all;
- read_file(path): any file of the library, by the path a search shows (Mathlib/Order/Lattice.lean).

Nothing is written, compiled or charged: a search is no compile.
"""

from __future__ import annotations

import copy
import json
import os
import re
import time
from pathlib import Path

import yaml

LIB_DIR = Path(__file__).resolve().parent / "library"
FILE = "LIBRARY.yaml"
NAME = re.compile(r"^[a-z][a-z0-9_-]{0,31}$")
KEYS = {"title", "root", "prefix", "suffixes", "compiled", "package", "note", "namespace", "exclude", "index", "imports"}
IMPORTS = ("always", "offered")
# an index's sections, one per file, and the line that counts what it lists (MechLib/INDEX.md)
SECTION = re.compile(r"^##\s+`([^`]+)`")
ENTRY = "- `"
COUNT_LINE = re.compile(r"^\d[\d,]* declarations in \d[\d,]* files\.$", re.M)
IMPORT_LINE = re.compile(r"^\s*import\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
USES_FILE = "library_uses.json"  # beside an accepted submission's receipt: what it uses of the run's libraries
# what Lean adds to a declaration's name for the constants it makes itself (a proof it sets apart, an equation)
MADE_BY_LEAN = re.compile(r"^(_.*|eq_\d+|eq_def|match_\d+|proof_\d+|sizeOf_spec|congr_simp|induct|induct_unfolding|fun_cases)$")
DECLARES = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                      r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([A-Za-z_][\w.'!?]*)", re.M)
# a line that declares something, whatever attributes and modifiers stand before the keyword
DECLARATION = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial|public|scoped|local)\s+)*"
                         r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|alias|axiom|opaque)\b")
LINE_CHARS = 240       # of a matching line, as search_library shows any line
STATEMENT_CHARS = 480  # of a declaration with the following lines of its statement
STATEMENT_LINES = 5
SEARCH_SECONDS = 30.0  # a search that has not finished by then stops and says so


class LibraryError(ValueError):
    pass


# the description files -------------------------------------------------------------------------
def known() -> list[str]:
    """The libraries that have a description file."""
    return sorted(p.name for p in LIB_DIR.iterdir() if (p / FILE).is_file()) if LIB_DIR.is_dir() else []


def _relative(value, what: str, name: str) -> str:
    if not isinstance(value, str) or not value or value.startswith("/") or ".." in Path(value).parts:
        raise LibraryError(f"library {name}: {what} must be a path inside the library, relative, without '..'")
    return value


def definition(name: str) -> dict:
    """A library as its file describes it, checked."""
    if not isinstance(name, str) or not NAME.match(name) or not (LIB_DIR / name / FILE).is_file():
        raise LibraryError(f"no library {name!r}: the libraries are {', '.join(known()) or 'none'} ({LIB_DIR.name}/<name>/{FILE})")
    raw = yaml.safe_load((LIB_DIR / name / FILE).read_text())
    if not isinstance(raw, dict) or set(raw) - KEYS:
        raise LibraryError(f"library {name}: {FILE} is a mapping with keys among {sorted(KEYS)}")
    title, note = raw.get("title"), raw.get("note") or ""
    if not isinstance(title, str) or not title.strip() or not isinstance(note, str):
        raise LibraryError(f"library {name}: title and note are text, and a title is required")
    prefix = _relative(raw.get("prefix"), "prefix", name)
    suffixes = raw.get("suffixes") or [".lean"]
    if not isinstance(suffixes, list) or any(not isinstance(s, str) or not s.startswith(".") for s in suffixes):
        raise LibraryError(f"library {name}: suffixes is a list such as [.lean]")
    package = raw.get("package")
    if package is not None and not isinstance(package, str):
        raise LibraryError(f"library {name}: package is the package's name in lake-manifest.json")
    namespace = raw.get("namespace")
    if namespace is not None and (not isinstance(namespace, str) or not re.fullmatch(r"[A-Za-z_]\w*(\.[A-Za-z_]\w*)*", namespace)):
        raise LibraryError(f"library {name}: namespace is the Lean namespace its declarations are in, such as MechLib")
    prefix = prefix if prefix.endswith("/") else prefix + "/"

    def own_file(value, what):  # a file of the library: under its prefix, with one of its suffixes
        rel = _relative(value, what, name)
        if not rel.startswith(prefix) or Path(rel).suffix not in suffixes:
            raise LibraryError(f"library {name}: {what} names files of it ({prefix}..., ending {' or '.join(suffixes)})")
        return rel

    exclude = raw.get("exclude") or []
    if not isinstance(exclude, list):
        raise LibraryError(f"library {name}: exclude is a list of its files, such as [{prefix}A.lean]")
    exclude = sorted({own_file(x, "exclude") for x in exclude})
    index = own_file(raw["index"], "index") if raw.get("index") is not None else None
    if index in exclude:
        raise LibraryError(f"library {name}: its index cannot be a file it leaves out")
    imports = raw.get("imports", "always")
    if imports not in IMPORTS:
        raise LibraryError(f"library {name}: imports is `offered` (its modules importable only in a run that offers it) "
                           "or `always`")
    return {"name": name, "title": title.strip(), "root": _relative(raw.get("root"), "root", name),
            "prefix": prefix, "suffixes": list(suffixes),
            "compiled": _relative(raw["compiled"], "compiled", name) if raw.get("compiled") else None,
            "package": package, "note": " ".join(note.split()), "namespace": namespace,
            "exclude": exclude, "index": index, "imports": imports}


def same_files(a: dict, b: dict) -> bool:
    """Whether two libraries are views of the same files (mechlib and mechlib-plus): a run offers one of them."""
    return a["root"] == b["root"] and a["prefix"] == b["prefix"]


def of_run(cfg: dict) -> list[dict]:
    """The libraries a run offers (open_lane.libraries), as their files describe them; none for a run that
    names none."""
    return [definition(name) for name in (cfg.get("open_lane") or {}).get("libraries") or []]


def named(libs: list[dict], name) -> dict:
    for lib in libs:
        if lib["name"] == name:
            return lib
    raise LibraryError(f"no library {name!r} in this run: " + (", ".join(lib["name"] for lib in libs) or "it offers none"))


# the files ---------------------------------------------------------------------------------------
def source_root(lib: dict, lean_project: Path) -> Path:
    """The folder the library's files are under: the agent's path, joined to it, is the file."""
    return Path(lean_project) / lib["root"]


_FILES: dict[str, list[tuple[str, Path]]] = {}  # per source folder, for the life of the process: a library does not change in a run


def files(lib: dict, lean_project: Path) -> list[tuple[str, Path]]:
    """Every file of the library, as (the path the agent names, the file), in the order of the paths: not the
    files it leaves out (exclude). No link is followed or listed."""
    root = source_root(lib, lean_project)
    key = f"{root}\0{lib['prefix']}\0{','.join(lib['suffixes'])}"
    if key not in _FILES:
        top = root / lib["prefix"]
        found = []
        if top.is_dir() and not top.is_symlink():
            for folder, dirs, names in os.walk(top, followlinks=False):
                dirs[:] = sorted(d for d in dirs if not os.path.islink(os.path.join(folder, d)))
                for n in names:
                    p = Path(folder) / n
                    if p.suffix in lib["suffixes"] and not p.is_symlink():
                        found.append((p.relative_to(root).as_posix(), p))
        _FILES[key] = sorted(found)
    left_out = set(lib.get("exclude") or [])
    return [f for f in _FILES[key] if f[0] not in left_out] if left_out else _FILES[key]


def text(lib: dict, rel: str, path: Path) -> str:
    """A file of the library as the library serves it, to search_library and read_file alike: the file, and
    its index without the sections of the files the library leaves out, the count of what it lists counted
    again from what is left."""
    whole = path.read_text(errors="replace")
    left_out = set(lib.get("exclude") or [])
    if rel != lib.get("index") or not left_out:
        return whole
    kept, skip = [], False
    for line in whole.splitlines(keepends=True):
        m = SECTION.match(line)
        if m:
            skip = m.group(1) in left_out
        elif line.startswith("#"):  # any other heading ends a file's section
            skip = False
        if not skip:
            kept.append(line)
    out = "".join(kept)
    if whole.endswith("\n"):  # a cut last section leaves the blank line before it: end as the file ends
        out = out.rstrip("\n") + "\n"
    sections = sum(1 for line in out.splitlines() if SECTION.match(line))
    entries = sum(1 for line in out.splitlines() if line.startswith(ENTRY))
    return COUNT_LINE.sub(f"{entries:,} declarations in {sections:,} files.", out)


def module_of(rel: str) -> str | None:
    """The Lean module a file of a library is (MechLib/Margins.lean is MechLib.Margins); None for other files."""
    return rel[: -len(".lean")].replace("/", ".") if rel.endswith(".lean") else None


def root_module(lib: dict) -> str:
    """The module name a library's modules start with: MechLib for the prefix MechLib/."""
    return lib["prefix"].rstrip("/").replace("/", ".")


def served(libs: list[dict], lean_project: Path, path) -> Path | None:
    """The file a path names in one of the libraries, or None: the path starts with a library's prefix, has one
    of its suffixes, is not a file the library leaves out, goes through no link and stays inside the library."""
    found = _serving(libs, lean_project, path)
    return found[1] if found else None


def served_text(libs: list[dict], lean_project: Path, path) -> str | None:
    """The text of the file a path names in one of the libraries, as the library serves it (text); None when
    it serves no such file."""
    found = _serving(libs, lean_project, path)
    return text(found[0], path, found[1]) if found else None


def _serving(libs: list[dict], lean_project: Path, path) -> tuple[dict, Path] | None:
    """The library and the file for a path, when the path is, letter for letter, one the library lists (files):
    so no other spelling of a path (MechLib/./A.lean, another letter case on a file system that ignores it)
    reaches a file the library leaves out."""
    if not isinstance(path, str) or path.startswith("/") or "\0" in path or ".." in Path(path).parts:
        return None
    for lib in libs:
        if not path.startswith(lib["prefix"]) or Path(path).suffix not in lib["suffixes"]:
            continue
        p = dict(files(lib, lean_project)).get(path)  # the listing is kept; the lookup is a millisecond on Mathlib
        if p is not None and p.is_file() and not p.is_symlink():
            return lib, p
    return None


# searching ---------------------------------------------------------------------------------------
def _statement(lines: list[str], i: int) -> str:
    """A declaration's line with the following lines of its statement (to its `:=`, `where` or `|`), in one
    line, for a search result: enough to read what a theorem says without opening the file."""
    text = lines[i].strip()
    j = i + 1
    while (":=" not in text and not text.endswith((" where", " by")) and j < len(lines) and j - i < STATEMENT_LINES
           and lines[j][:1] in (" ", "\t") and lines[j].strip() and not lines[j].lstrip().startswith(("|", "--", "/-"))):
        text += " " + lines[j].strip()
        j += 1
    return text[:STATEMENT_CHARS]


def search(lib: dict, lean_project: Path, rx: re.Pattern, n: int, under: str | None = None, seconds: float = SEARCH_SECONDS) -> dict:
    """The lines of the library that match `rx`, as file:line: text: up to n, the lines that declare something
    first (each with its statement; the match is in the name or the statement), then the others, each kind in
    the order of the files. `total` counts every
    matching line, shown or not; `under` keeps the search to the files whose path starts with it."""
    if under is not None:
        if not isinstance(under, str) or under.startswith("/") or ".." in Path(under).parts:
            raise LibraryError(f"under must be a path in the library, such as {lib['prefix']}<Folder>")
        if not under.startswith(lib["prefix"].rstrip("/")):
            raise LibraryError(f"under must start with {lib['prefix']} (the paths of {lib['title']} do)")
    declared: list[str] = []
    other: list[str] = []
    total = searched = 0
    stopped = False
    t0 = time.monotonic()
    for rel, f in files(lib, lean_project):
        if under and not rel.startswith(under):
            continue
        if time.monotonic() - t0 > seconds:
            stopped = True
            break
        try:
            lines = text(lib, rel, f).splitlines()  # as read_file shows it: the index without what is left out
        except OSError:
            continue
        searched += 1
        at, open_statement, shown = None, False, set()  # the declaration whose statement the lines are in
        for i, line in enumerate(lines):
            if DECLARATION.match(line):
                at, open_statement = i, True
            elif open_statement and line.strip() and not line[:1].isspace():
                open_statement = False  # something else begins at the margin
            if rx.search(line):
                total += 1
                # A match counts for a declaration when it is in what the declaration says: its name or its
                # statement, on whichever of the statement's lines, before `:=`. The declaration is then shown
                # once, whole. A proof that merely uses the name searched for is a use, like any other line.
                if open_statement and rx.search(line.split(":=", 1)[0]):
                    if at not in shown and len(declared) < n:
                        declared.append(f"{rel}:{at + 1}: {_statement(lines, at)}")
                    shown.add(at)
                elif len(other) < n:
                    other.append(f"{rel}:{i + 1}: {line.rstrip()[:LINE_CHARS]}")
            if open_statement and ":=" in line:
                open_statement = False
    hits = (declared + other)[:n]
    return {"hits": hits, "total": total, "declarations": min(len(declared), len(hits)), "files_searched": searched, "stopped": stopped}


# what a run records and checks -------------------------------------------------------------------
def revision(lib: dict, lean_project: Path) -> str | None:
    """The package's revision as the Lean project's lake-manifest.json pins it; None when it says none."""
    if not lib.get("package"):
        return None
    try:
        manifest = json.loads((Path(lean_project) / "lake-manifest.json").read_text())
    except (OSError, ValueError):
        return None
    for package in manifest.get("packages") or []:
        if isinstance(package, dict) and package.get("name") == lib["package"]:
            return package.get("rev")
    return None


def status(lib: dict, lean_project: Path) -> dict:
    """What there is of a library in a Lean project: its source files, how many have a compiled module (None
    when the library's file does not say where those are), and its revision."""
    listed = files(lib, lean_project)
    modules = [rel for rel, _ in listed if rel.endswith(".lean")]  # what Lean compiles; a list beside them is text
    compiled = None
    if lib.get("compiled"):
        base = source_root(lib, lean_project) / lib["compiled"]
        compiled = sum(1 for rel in modules if (base / rel).with_suffix(".olean").is_file())
    return {"name": lib["name"], "title": lib["title"], "files": len(listed), "modules": len(modules), "compiled": compiled,
            "revision": revision(lib, lean_project), "left_out": list(lib.get("exclude") or [])}


def check(libs: list[dict], lean_project: Path) -> list[dict]:
    """Before a run starts: every library it offers is there, a library that leaves files out names files the
    Lean project has, and none of the modules it serves imports one it leaves out (that import would bring the
    left-out theorems along). Returns their status, which the run records."""
    out = []
    for i, lib in enumerate(libs):
        for other in libs[:i]:
            if same_files(lib, other):
                raise LibraryError(f"the run offers {other['name']} and {lib['name']}, two views of the same files: offer one")
        s = status(lib, lean_project)
        if not s["files"]:
            raise LibraryError(f"the run offers {lib['title']} (open_lane.libraries), and the Lean project has no source of it "
                               f"under {lib['root']}/{lib['prefix']} (in the Lean project: lake update, or lake exe cache get)")
        root = source_root(lib, lean_project)
        missing = [rel for rel in lib.get("exclude") or [] if not (root / rel).is_file()]
        if missing:
            raise LibraryError(f"library {lib['name']} leaves out {', '.join(missing)}, which the Lean project does not have: "
                               f"a file was renamed or removed, and {LIB_DIR.name}/{lib['name']}/{FILE} must say what to leave out now")
        left_out = {module_of(rel) for rel in lib.get("exclude") or []} - {None}
        for rel, f in files(lib, lean_project):
            reached = [m for m in module_imports(f.read_text(errors="replace")) if m in left_out] if left_out and rel.endswith(".lean") else []
            if reached:
                raise LibraryError(f"library {lib['name']} serves {rel}, which imports {', '.join(reached)}: a file it leaves out "
                                   "would come along with every import of it")
        out.append(s)
    return out


def module_imports(source: str) -> list[str]:
    """The imports at the head of a Lean module, read as the Lean service reads them: blank lines and `--`
    comments are skipped, and the first other line ends them."""
    out = []
    for line in source.splitlines():
        t = line.strip()
        if not t or t.startswith("--"):
            continue
        m = IMPORT_LINE.match(line)
        if not m:
            break
        out.append(m.group(1))
    return out


# what a proof may import -------------------------------------------------------------------------
def guarded_roots() -> dict[str, list[str]]:
    """The module names whose modules a proof may import only as far as its run offers them (the libraries
    with `imports: offered`, whether or not the run offers one): MechLib, with the libraries that serve it."""
    out: dict[str, list[str]] = {}
    for name in known():
        try:
            lib = definition(name)
        except LibraryError:
            continue
        if lib["imports"] == "offered":
            out.setdefault(root_module(lib), []).append(name)
    return out


def importable(libs: list[dict], lean_project: Path) -> set[str]:
    """The modules under a guarded root that the run's libraries serve: the files they list, as modules."""
    roots = guarded_roots()
    return {m for lib in libs if root_module(lib) in roots for rel, _ in files(lib, Path(lean_project)) if (m := module_of(rel))}


def refused_import(libs: list[dict], lean_project: Path, name: str) -> str | None:
    """Why a module of the agent's may not import `name` in this run, as a clause to follow the name ("is not
    ..."), or None when it may (or when no library guards it: Mathlib, CompactCheck and the protected modules
    are the Lean service's to judge). It names only what the agent wrote and what the run offers."""
    for root in guarded_roots():
        if name != root and not name.startswith(root + "."):
            continue
        offered = [lib for lib in libs if root_module(lib) == root]
        if not offered:
            return "is not importable in this run: it offers no library with that module"
        if name in importable(offered, lean_project):
            return None
        lib = offered[0]
        if name == root:
            return (f"would import the whole of {lib['title']}: import the files you use one by one "
                    f"(`import {root}.<File>`, as search_library and read_file show them)")
        return (f"is not a module of {lib['title']} as this run offers it: import a file that search_library and "
                f"read_file show ({lib['prefix']}...)")
    return None


def status_line(s: dict) -> str:
    rev = f" at {s['revision'][:12]}" if s.get("revision") else ""
    line = f"{s['title']}{rev}: {s['files']:,} source files the agent can search and read"
    if s.get("left_out"):  # for whoever starts the run: which view of the library this is
        line += f" (as {s['name']}, which leaves out {', '.join(s['left_out'])})"
    if s.get("compiled") is not None:
        missing = s.get("modules", s["files"]) - s["compiled"]
        line += (", every one compiled" if not missing else
                 f"; {missing:,} of them have no compiled module here, and an import of one of those fails")
    return line


# what the agent is told --------------------------------------------------------------------------
def describe(libs: list[dict]) -> str:
    """For the prompt, after what the surface says the tools reach of the Lean project."""
    if not libs:
        return ""
    lines = ["Besides those files, this run lets you search and read whole libraries of general mathematics, which are "
             "the same for every network. A search or a read of one is no compile and uses up none of your budgets."]
    for lib in libs:
        lines.append(f"- {lib['title']}: search_library with library \"{lib['name']}\" searches every file of it (lines that "
                     f"declare a theorem, lemma or definition come first, with their statement), and read_file reads any "
                     f"file of it by the path a search shows ({lib['prefix']}...)." + (f" {lib['note']}" if lib["note"] else ""))
    return "\n".join(lines)


def extend_tools(table: dict, libs: list[dict]) -> dict:
    """A session's tools with the libraries its run offers: search_library takes `library` and `under`, and
    read_file's description says what else it reads. The table itself when the run offers none."""
    if not libs:
        return table
    t = copy.deepcopy(table)
    names = [lib["name"] for lib in libs]
    titles = ", ".join(f"{lib['title']} (library \"{lib['name']}\", paths {lib['prefix']}...)" for lib in libs)
    s = t["search_library"]
    s["description"] += (f" With `library`, the search is of a whole library of general mathematics that this run offers "
                         f"instead: {titles}. There, lines that declare something (theorem, lemma, def, ...) come first, "
                         "each with the lines of its statement, and `total` says how many lines matched in all; `under` "
                         "keeps the search to the files under a path.")
    s["schema"]["properties"]["library"] = {"type": "string", "enum": names,
                                            "description": "optional: search this library instead of the run's own files"}
    s["schema"]["properties"]["under"] = {"type": "string",
                                          "description": f"optional, with library: only the files whose path starts with this "
                                                         f"(for example {libs[0]['prefix']}Order)"}
    t["read_file"]["description"] += (" The exception is a file of a library of general mathematics that this run offers, "
                                      f"read the same way by the path a search shows: {', '.join(lib['prefix'] + '...' for lib in libs)}.")
    return t


# what a proof uses of a library ---------------------------------------------------------------------

def recorded(libs: list[dict]) -> list[dict]:
    """The libraries whose use a run records: those that say which namespace their declarations are in."""
    return [lib for lib in libs if lib.get("namespace")]


def _declaration(name: str, namespace: str) -> str:
    """The library declaration behind a constant's name: without the namespace, and without what Lean adds
    for the constants it makes itself."""
    parts = name[len(namespace) + 1:].split(".")
    while len(parts) > 1 and MADE_BY_LEAN.match(parts[-1]):
        parts.pop()
    return ".".join(parts)


def declared_in(lib: dict, lean_project: Path) -> dict[str, str]:
    """Which source file of the library declares a name (as the sources read; a name they do not show is absent)."""
    out: dict[str, str] = {}
    for rel, f in files(lib, Path(lean_project)):
        if not rel.endswith(".lean"):
            continue
        try:
            text = f.read_text(errors="replace")
        except OSError:
            continue
        for m in DECLARES.finditer(text):
            out.setdefault(m.group(1), rel)
    return out


def uses_of_submission(libs: list[dict], lean_project: Path, submission: Path, timeout_s: float | None = None) -> dict:
    """Which declarations of the run's libraries an accepted submission mentions, anywhere in the modules the
    service compiled for it: in a statement, a definition or a proof. Lean is asked (core.open_lane.inspect).
    Raises InspectError when it could not be."""
    from . import inspect

    which = recorded(libs)
    oleans, protected, network = inspect.submission_oleans(Path(submission))
    extra = [x for lib in which for x in ("--mentions", lib["namespace"])]
    info = inspect.inspect_oleans(inspect.lean_binary(Path(lean_project)), oleans, protected, cwd=Path(lean_project), extra=extra,
                                  network=network, **({"timeout_s": timeout_s} if timeout_s else {}))
    found = info.get("mentions")
    if not isinstance(found, list) or any(not isinstance(m, dict) or not isinstance(m.get("name"), str)
                                          or not isinstance(m.get("by"), list) for m in found):
        raise inspect.InspectError("Lean's answer about the libraries is not of the expected shape")
    out = {}
    for lib in which:
        ns = lib["namespace"]
        homes = declared_in(lib, lean_project)
        by: dict[str, set] = {}
        for m in found:
            if m["name"].startswith(ns + "."):
                by.setdefault(_declaration(m["name"], ns), set()).update(str(u) for u in m["by"])
        out[lib["name"]] = {"namespace": ns,
                            "declarations": [{"name": d, "file": homes.get(d), "by": sorted(by[d])} for d in sorted(by)]}
    return {"libraries": out}


def uses(libs: list[dict], lean_project: Path, submission: Path) -> dict | None:
    """The same, kept beside the receipt (library_uses.json) and read from there once it is. None for a run
    that records no library's use. A record, and nothing a score depends on: when Lean cannot be asked, the
    answer says so and is not kept, so that it is asked again."""
    from . import inspect

    if not recorded(libs):
        return None
    f = Path(submission) / USES_FILE
    if f.is_file():
        try:
            kept = json.loads(f.read_text())
            if isinstance(kept, dict) and isinstance(kept.get("libraries"), dict):
                return kept
        except ValueError:
            pass
    try:
        found = uses_of_submission(libs, lean_project, submission)
    except (inspect.InspectError, OSError, ValueError) as exc:
        return {"libraries": {}, "unknown": f"Lean could not be asked: {exc}"}
    tmp = f.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(found, indent=1))
    tmp.replace(f)
    return found


def uses_summary(found: dict | None) -> dict | None:
    """For a record: per library, the names of the declarations a proof uses (and, apart, that it is not known)."""
    if found is None:
        return None
    out = {name: [d["name"] for d in lib["declarations"]] for name, lib in found.get("libraries", {}).items()}
    if found.get("unknown"):
        out["unknown"] = found["unknown"]
    return out


def uses_line(summary: dict | None, libs: list[dict] | None = None) -> str:
    """One line for a report: what a proof uses of the libraries it was offered."""
    if not summary:
        return ""
    titles = {lib["name"]: lib["title"] for lib in libs or []}
    parts = [f"{titles.get(name, name)}: {', '.join(f'`{d}`' for d in names) if names else 'nothing'}"
             for name, names in summary.items() if name != "unknown"]
    if summary.get("unknown"):
        parts.append("not known (Lean could not be asked)")
    return "; ".join(parts)

