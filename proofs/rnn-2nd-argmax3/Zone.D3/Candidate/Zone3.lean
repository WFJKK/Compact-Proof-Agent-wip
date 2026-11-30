import Candidate.Zone

namespace Candidate.Zone

open CompactCheck Protected.N_rnn_2nd_argmax3_k1024_s0 Candidate.Cell Candidate.BoxMath Candidate.Box

/-- as `zone`, with one band width per tie plane: `w01` for k0=k1, `w12` for k1=k2, `w02` for k0=k2 -/
def zone3 (mask : List Nat) (w01 w12 w02 : Nat) (a0 a1 a2 s : Nat) : Bool :=
  if 128 ≤ s then true
  else if 32 ≤ s then mask.getD ((a0 / 64) * 256 + (a1 / 64) * 16 + a2 / 64) 0 != 0
  else if s = 16 then
    (mask.getD ((a0 / 64) * 256 + (a1 / 64) * 16 + a2 / 64) 0 != 0) &&
    (decide (dist (a0 / 16) (a1 / 16) ≤ w01) || decide (dist (a1 / 16) (a2 / 16) ≤ w12) ||
      decide (dist (a0 / 16) (a2 / 16) ≤ w02))
  else false

/-- plan: `[w01, w12, w02, mask entries (16³, row-major) ...]` -/
def D3 (plan : List Nat) : Checker := fun I => do
  let sv ← I.weightShape "values"
  let si ← I.weightShape "input"
  let sr ← I.weightShape "recurrent"
  let so ← I.weightShape "readout"
  let nv ← I.weightSize "values"
  let ni ← I.weightSize "input"
  let nr ← I.weightSize "recurrent"
  let no ← I.weightSize "readout"
  if sv == [1024, 1] && si == [4] && sr == [4, 4] && so == [3, 4] && nv == 1024 && ni == 4 &&
      nr == 16 && no == 12 then
    let mono ← monoLoop I 1023
    zoct I (zone3 (plan.drop 3) (plan.getD 0 0) (plan.getD 1 0) (plan.getD 2 0)) 7 mono 1024 0 0 0
  else
    I.fail

theorem D3_sound (plan : List Nat) : ∀ (w : Weights ℚ) (c : Cert) (n : Nat) (cost : Cost),
    CostM.exec (D3 plan Interp.counting) ⟨w, c⟩ = some (n, cost) → n ≤ numCorrect graph w task := by
  intro w c n cost h
  rw [CostM.exec, D3] at h
  simp only [Interp.counting_bind, CostM.run_bind, CostM.weightShape, CostM.weightSize] at h
  rcases hlv : List.lookup "values" w with _ | tv <;> simp only [hlv] at h
  · cases h
  rcases hli : List.lookup "input" w with _ | ti <;> simp only [hli] at h
  · cases h
  rcases hlr : List.lookup "recurrent" w with _ | tr <;> simp only [hlr] at h
  · cases h
  rcases hlo : List.lookup "readout" w with _ | tro <;> simp only [hlo] at h
  · cases h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨hsv, hsi⟩, hsr⟩, hso⟩, hnv⟩, hni⟩, hnr⟩, hno⟩ := hcond
    unfold numCorrect
    rw [allInputs_cells]
    obtain ⟨mono, k, hmono, h⟩ := bind_some h
    cases mono with
    | false =>
      rw [zoct_zero (env := ⟨w, c⟩) _ _ _ _ _ _ _ _ _ h]
      exact Nat.zero_le _
    | true =>
      have hm := monoLoop_spec (env := ⟨w, c⟩) hlv 1023 _ _ hmono
      exact zoct_spec (env := ⟨w, c⟩) hlv hsv hnv hli hsi hni hlr hsr hnr hlo hso hno hm _ 7 true 1024 0 0 0
        (by omega) (by omega) (by omega) (by omega) _ _ _ h
  · exact absurd h (by
      show ¬ (CostM.fail.run ⟨w, c⟩ [] = some (n, cost))
      simp [CostM.fail])

end Candidate.Zone
