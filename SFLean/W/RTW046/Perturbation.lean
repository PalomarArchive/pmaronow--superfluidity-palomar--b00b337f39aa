module

public import SFLean.W.RTW046.Refinement

@[expose] public section

noncomputable section
namespace SFLean.Full.W.RTW046
open SFLean.Full.Routes

lemma perturb_bounds (n : ℕ) (ω : Noise) (j : Fin 2) (s : ℕ) :
    -((min s (n-s):ℕ):ℤ) ≤ perturb n ω j s ∧
    perturb n ω j s ≤ (min s (n-s):ℕ) := by
  let m := min s (n-s)
  have hp := OAI.HardSphere.DyadicSkeleton.position_abs_le ω j m
  change |position ω j m| ≤ (m:ℝ)/2 at hp
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : (-(m:ℤ):ℝ) ≤ position ω j m / 8 := by
    push_cast
    linarith [(abs_le.mp hp).1]
  have hhi : position ω j m / 8 ≤ (m:ℝ) := by
    linarith [(abs_le.mp hp).2]
  refine ⟨Int.le_floor.mpr (by simpa only [Int.cast_neg] using hlo), ?_⟩
  have hf := (Int.floor_le (position ω j m / 8)).trans hhi
  exact_mod_cast hf

@[simp] lemma perturb_zero (n : ℕ) (ω : Noise) (j : Fin 2) : perturb n ω j 0 = 0 := by
  simp [perturb, position]

@[simp] lemma perturb_end (n : ℕ) (ω : Noise) (j : Fin 2) : perturb n ω j n = 0 := by
  simp [perturb, position]

end SFLean.Full.W.RTW046
