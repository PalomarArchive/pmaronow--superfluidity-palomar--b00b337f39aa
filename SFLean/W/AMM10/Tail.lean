module

public import SFLean.W.AMM10.Laplace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.W.AMM10
open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM10

theorem exit_count_chernoff (s u : ℝ) (k : ℕ) (y : R3) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    motion u y {z | k ≤ halfExitCount z} ≤
      ENNReal.ofReal (Real.exp (s*u/2))*exitLaplaceIntegral s u k y := by
  have hm : MeasurableSet {z : SinglePath | k ≤ halfExitCount z} :=
    measurableSet_le measurable_const F2SAN005.measurable_halfExitCount
  rw [← lintegral_indicator_one hm]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (s*u/2))*exitWeight s u k z ∂motion u y := by
      apply lintegral_mono
      intro z
      by_cases hk : k ≤ halfExitCount z
      · have he := exitTime_le_half_of_count z k hk
        simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left hk,
          exitWeight, ite_eq_left he]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.one_le_ofReal.mpr
        apply Real.one_le_exp_iff.mpr
        have hsu : 0 ≤ s*u := mul_nonneg hs hu
        nlinarith [mul_le_mul_of_nonneg_left he hsu]
      · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_right hk]
        exact bot_le
    _ = _ := lintegral_const_mul _ (exitWeight_measurable s u k)

theorem chernoff_optimization (A b t : ℝ) (k : ℕ)
    (hA : 0 < A) (hb : 0 < b) (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.exp ((b*(k:ℝ)/t)^2*t/2) *
        (A*Real.exp (-b*Real.sqrt ((b*(k:ℝ)/t)^2)))^k ≤
      Real.exp ((Real.log A)^2/b^2)*Real.exp (-(b^2/4)*(k:ℝ)^2/t) := by
  have hbt : 0 ≤ b*(k:ℝ)/t := by positivity
  rw [Real.sqrt_sq hbt]
  have hpow : (A*Real.exp (-b*(b*(k:ℝ)/t)))^k =
      Real.exp ((k:ℝ)*(Real.log A-b*(b*(k:ℝ)/t))) := by
    nth_rw 1 [← Real.exp_log hA]
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hb2 : 0 < b^2 := sq_pos_of_pos hb
  have hsquare : 0 ≤ (b^2*(k:ℝ)-2*t*Real.log A)^2 := sq_nonneg _
  have hquad : (k:ℝ)*Real.log A ≤ b^2/4*(k:ℝ)^2/t+(Real.log A)^2/b^2*t := by
    have hnonneg := div_nonneg hsquare
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ht.le) hb2.le)
    have hid : (b^2*(k:ℝ)-2*t*Real.log A)^2/(4*t*b^2) =
        b^2/4*(k:ℝ)^2/t+(Real.log A)^2/b^2*t-(k:ℝ)*Real.log A := by
      field_simp
      ring
    rw [hid] at hnonneg
    linarith
  have hconstant : (Real.log A)^2/b^2*t ≤ (Real.log A)^2/b^2 :=
    mul_le_of_le_one_right (by positivity) ht1
  have heq : (b*(k:ℝ)/t)^2*t/2 +
      (k:ℝ)*(Real.log A-b*(b*(k:ℝ)/t)) =
      -(b^2/2)*(k:ℝ)^2/t+(k:ℝ)*Real.log A := by
    field_simp
    ring
  rw [heq]
  ring_nf at hquad hconstant ⊢
  linarith

theorem ExitLaplaceReductionStatement_of_iteration
    (hiteration : ExitLaplaceIterationStatement) :
    SFLean.Full.Contrib.AMM.ExitLaplaceReductionStatement := by
  intro hprob hmax hmarkov
  obtain ⟨A, b, hA, hb, hsingle⟩ := single_exit_laplace hmax
  refine ⟨Real.exp ((Real.log A)^2/b^2), b^2/4, Real.exp_pos _, by positivity, ?_⟩
  intro t k y ht ht1
  have : IsProbabilityMeasure (motion t y) := (hprob t ht y).1
  by_cases hk : k = 0
  · subst k
    simp only [Nat.zero_le, Set.ofPred_true, measure_univ, Nat.cast_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0),
      mul_zero, zero_div, Real.exp_zero, mul_one]
    apply ENNReal.one_le_ofReal.mpr
    apply Real.one_le_exp_iff.mpr
    positivity
  · have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let s : ℝ := (b*(k:ℝ)/t)^2
    have hs : 0 < s := sq_pos_of_pos (div_pos (mul_pos hb hkpos) ht)
    have hiterate := hiteration hprob hmarkov s (A*Real.exp (-b*Real.sqrt s)) hs
      (by positivity) (fun u v hu _ => hsingle s u v hs hu) t k y ht ht1
    calc
      _ ≤ ENNReal.ofReal (Real.exp (s*t/2))*exitLaplaceIntegral s t k y :=
        exit_count_chernoff s t k y hs.le ht.le
      _ ≤ ENNReal.ofReal (Real.exp (s*t/2))*
          ENNReal.ofReal ((A*Real.exp (-b*Real.sqrt s))^k) :=
        by gcongr
      _ = ENNReal.ofReal (Real.exp (s*t/2)*(A*Real.exp (-b*Real.sqrt s))^k) := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (chernoff_optimization A b t k hA hb ht ht1)

end SFLean.Full.W.AMM10
