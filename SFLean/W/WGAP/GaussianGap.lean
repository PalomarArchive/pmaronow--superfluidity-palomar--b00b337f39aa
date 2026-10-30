module

public import SFLean.Full.Contrib.SUPT.Residuals
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace SFLean.Full.W.WGAP

lemma summable_cubic_gap :
    Summable (fun n : ℕ => ((n : ℝ) + 1)^3 * Real.exp (-(n : ℝ))) := by
  have hs := (summable_nat_add_iff 1).2
    (Real.summable_pow_mul_exp_neg_nat_mul 3 (r := 1) (by norm_num))
  convert hs.mul_right (Real.exp 1) using 1
  funext n
  simp only [Nat.cast_add, Nat.cast_one, neg_one_mul]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem GaussianGapStatement_holds : SFLean.Full.Contrib.SUPT.GaussianGapStatement := by
  refine ⟨∑' n : ℕ, ((n : ℝ) + 1)^3 * Real.exp (-(n : ℝ)), ?_, ?_⟩
  · exact summable_cubic_gap.tsum_pos (fun n => by positivity) 0 (by norm_num)
  intro m x _hm hx
  have hle (n : ℕ) :
      ((n : ℝ) + 1)^3 * Real.exp (-(n : ℝ) * x) ≤
        ((n : ℝ) + 1)^3 * Real.exp (-(n : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1)^3 * Real.exp (-(n : ℝ) * x)) :=
    summable_cubic_gap.of_nonneg_of_le (fun n => by positivity) hle
  have hfactor (n : ℕ) :
      ((n : ℝ) + 1)^3 * Real.exp (-(m + n) * x) =
        (((n : ℝ) + 1)^3 * Real.exp (-(n : ℝ) * x)) * Real.exp (-m * x) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ⟨(hs.mul_right (Real.exp (-m * x))).congr (fun n => (hfactor n).symm), ?_⟩
  calc
    (∑' n : ℕ, ((n : ℝ) + 1)^3 * Real.exp (-(m + n) * x)) =
        (∑' n : ℕ, ((n : ℝ) + 1)^3 * Real.exp (-(n : ℝ) * x)) *
          Real.exp (-m * x) := by
      simp_rw [hfactor]
      rw [tsum_mul_right]
    _ ≤ (∑' n : ℕ, ((n : ℝ) + 1)^3 * Real.exp (-(n : ℝ))) *
        Real.exp (-m * x) :=
      mul_le_mul_of_nonneg_right (Summable.tsum_le_tsum hle hs summable_cubic_gap)
        (Real.exp_nonneg _)

end SFLean.Full.W.WGAP
