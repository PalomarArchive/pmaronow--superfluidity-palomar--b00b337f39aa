module

public import SFLean.Full.Routes.EnvironmentNodes
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW011

lemma sqrt_le_exp_neg_one (q : ℝ) (hq : q ≤ Real.exp (-2)) :
    Real.sqrt q ≤ Real.exp (-1) := by
  apply (Real.sqrt_le_left (Real.exp_pos _).le).mpr
  calc
    q ≤ Real.exp (-2) := hq
    _ = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num

lemma soft_geometric_term_le (Rc d m : ℕ) (q : ℝ) (hRc : 1 ≤ Rc)
    (hq0 : 0 ≤ q) (hq : q ≤ Real.exp (-2)) :
    (if d ≤ Rc * (m + 2) then q ^ (m + 1) else (0 : ℝ)) ≤
      Real.sqrt q ^ (m + 1) * (Real.exp 1 * Real.exp (-(d : ℝ) / Rc)) := by
  by_cases hm : d ≤ Rc * (m + 2)
  · rw [ite_eq_left hm]
    have hR : (0 : ℝ) < Rc := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hRc)
    have hd : (d : ℝ) / Rc ≤ (m : ℝ) + 2 := by
      apply (div_le_iff₀ hR).mpr
      have hc : (d : ℝ) ≤ (Rc : ℝ) * ((m : ℝ) + 2) := by exact_mod_cast hm
      nlinarith
    calc
      q ^ (m + 1) = Real.sqrt q ^ (m + 1) * Real.sqrt q ^ (m + 1) := by
        rw [← mul_pow, Real.mul_self_sqrt hq0]
      _ ≤ Real.sqrt q ^ (m + 1) * Real.exp (-((m + 1 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.sqrt_nonneg q) _)
        calc
          Real.sqrt q ^ (m + 1) ≤ Real.exp (-1) ^ (m + 1) :=
            pow_le_pow_left₀ (Real.sqrt_nonneg q) (sqrt_le_exp_neg_one q hq) _
          _ = Real.exp (-((m + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
      _ ≤ Real.sqrt q ^ (m + 1) * (Real.exp 1 * Real.exp (-(d : ℝ) / Rc)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.sqrt_nonneg q) _)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        simp only [Nat.cast_add, Nat.cast_one, neg_div]
        linarith
  · rw [ite_eq_right hm]
    positivity

theorem SoftGeometricSeriesStatement_holds :
    SFLean.Full.Routes.SoftGeometricSeriesStatement := by
  intro Rc d q hRc hq0 hq
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs1 : Real.sqrt q < 1 :=
    (sqrt_le_exp_neg_one q hq).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hseries : HasSum (fun m : ℕ => Real.sqrt q ^ (m + 1))
      (Real.sqrt q / (1 - Real.sqrt q)) := by
    simpa only [pow_succ', div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hs0 hs1).mul_left (Real.sqrt q)
  have hmajor := hseries.mul_right (Real.exp 1 * Real.exp (-(d : ℝ) / Rc))
  have hnonneg : ∀ m : ℕ,
      0 ≤ (if d ≤ Rc * (m + 2) then q ^ (m + 1) else (0 : ℝ)) := by
    intro m
    split_ifs <;> positivity
  have hbound := fun m => soft_geometric_term_le Rc d m q hRc hq0 hq
  have hsum := hmajor.summable.of_nonneg_of_le hnonneg hbound
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' m : ℕ, Real.sqrt q ^ (m + 1) *
        (Real.exp 1 * Real.exp (-(d : ℝ) / Rc)) :=
      hsum.tsum_le_tsum hbound hmajor.summable
    _ = Real.sqrt q / (1 - Real.sqrt q) *
        (Real.exp 1 * Real.exp (-(d : ℝ) / Rc)) := hmajor.tsum_eq
    _ = Real.exp 1 * Real.sqrt q / (1 - Real.sqrt q) *
        Real.exp (-(d : ℝ) / Rc) := by ring

end SFLean.Full.W.RTW011
