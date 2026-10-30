module

-- Reused proof work from RTW045.
public import SFLean.Full.Routes.Fix.Reuse.RTW045.Refinement
public import OAI.Analysis.HardSphere.Paths.NearPotential

@[expose] public section

noncomputable section

namespace SFLean.Full.Routes.Fix.Reuse.RTW045

open SFLean.Full.Routes

theorem perturb_zero (n : ℕ) (ω : Noise) (j : Fin 2) : perturb n ω j 0 = 0 := by
  simp [perturb, Routes.position]

theorem perturb_final (n : ℕ) (ω : Noise) (j : Fin 2) : perturb n ω j n = 0 := by
  simp [perturb, Routes.position]

theorem perturb_step (n : ℕ) (ω : Noise) (j : Fin 2) (s : ℕ) (hs : s < n) :
    |perturb n ω j (s+1) - perturb n ω j s| ≤ 1 := by
  have hp := OAI.HardSphere.DyadicSkeleton.position_lipschitz ω j
    (min (s+1) (n-(s+1))) (min s (n-s))
  change |position ω j (min (s+1) (n-(s+1))) - position ω j (min s (n-s))| ≤
    |((min (s+1) (n-(s+1)) : ℕ) : ℝ) - ((min s (n-s) : ℕ) : ℝ)| / 2 at hp
  have hf := OAI.HardSphere.DyadicSkeleton.fold_time_lipschitz n (s+1) s
    (by omega) (by omega)
  have hf' : |((min (s+1) (n-(s+1)) : ℕ) : ℝ) - ((min s (n-s) : ℕ) : ℝ)| ≤ 1 := by
    simpa using hf
  let a := position ω j (min (s+1) (n-(s+1))) / 8
  let b := position ω j (min s (n-s)) / 8
  have hab : |a-b| ≤ (1:ℝ)/16 := by
    dsimp [a, b]
    rw [← sub_div, abs_div]
    norm_num
    linarith
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  obtain ⟨hab₁, hab₂⟩ := abs_le.mp hab
  have hg : (-2:ℝ) < ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) ∧
      ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) < 2 := by
    push_cast
    constructor <;> linarith
  have hg' : (-2:ℤ) < ⌊a⌋ - ⌊b⌋ ∧ ⌊a⌋ - ⌊b⌋ < 2 := by exact_mod_cast hg
  change |⌊a⌋ - ⌊b⌋| ≤ 1
  rw [abs_le]
  omega

theorem areaBase_end (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    areaBase H ω b (H/64) = areaBase H ω (b+1) 0 := by
  apply vertex_ext
  intro j
  fin_cases b <;> fin_cases j <;>
    simp [areaBase, perturb_final, perturb_zero, intCoord, ofInt] <;> omega

theorem areaBase_distinct (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (hn : 0 < H/64) :
    areaBase H ω b 0 ≠ areaBase H ω b (H/64) := by
  intro he
  have he0 := congrArg (fun v => intCoord v 0) he
  fin_cases b <;>
    simp [areaBase, perturb_final, perturb_zero, intCoord, ofInt] at he0 <;> omega

theorem areaBase_step_length (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (s : ℕ)
    (hs : s < H/64) : (refine (areaBase H ω b s) (areaBase H ω b (s+1))).length ≤ 6 := by
  have hd := perturb_step (H/64) (ω.2 b) 0 s hs
  have he := perturb_step (H/64) (ω.2 b) 1 s hs
  rw [abs_le] at hd he
  rw [refine_length]
  fin_cases b <;>
    simp [areaBase, intCoord, ofInt] at hd he ⊢ <;> omega

end SFLean.Full.Routes.Fix.Reuse.RTW045
