module

public import SFLean.Full.Thermal.Sandwich.Majorization
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.SDX031

open SFLean.Full.Thermal.Sandwich

theorem realLaw_eq_volume : realLaw = (volume : Measure ℝ) :=
  (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume

theorem primitive_deriv (q u x : ℝ) :
    HasDerivAt (fun y : ℝ => -Real.exp (-q * y) * (q * (u + y) + 1))
      (q ^ 2 * Real.exp (-q * x) * (u + x)) x := by
  convert (((hasDerivAt_id x).const_mul (-q)).exp.neg.mul
    (((hasDerivAt_id x).const_add u).const_mul q |>.add_const 1)) using 1
  · ext y
    dsimp
  · dsimp
    ring

theorem primitive_tendsto (q u : ℝ) (hq : 0 < q) :
    Tendsto (fun x : ℝ => -Real.exp (-q * x) * (q * (u + x) + 1))
      atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-q * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hq)).mpr tendsto_id)
  have hx : Tendsto (fun x : ℝ => x * Real.exp (-q * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 q hq
  have ht : Tendsto
      (fun x : ℝ => -(q * u + 1) * Real.exp (-q * x) - q * (x * Real.exp (-q * x)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      (he.const_mul (-(q * u + 1))).sub (hx.const_mul q)
  apply ht.congr
  intro x
  ring

theorem reflected_integral (q u : ℝ) (hq : 0 < q) :
    IntegrableOn (fun x : ℝ => q ^ 2 * Real.exp (-q * x) * (u + x))
      (Ioi (-u)) realLaw ∧
    (∫ x in Ioi (-u), q ^ 2 * Real.exp (-q * x) * (u + x) ∂realLaw) =
      Real.exp (q * u) := by
  rw [realLaw_eq_volume]
  have hd := fun x (_ : x ∈ Ici (-u)) => primitive_deriv q u x
  have hn : ∀ x ∈ Ioi (-u), 0 ≤ q ^ 2 * Real.exp (-q * x) * (u + x) := by
    intro x hx
    exact mul_nonneg (mul_nonneg (sq_nonneg q) (Real.exp_pos _).le)
      (by change -u < x at hx; linarith)
  have ht := primitive_tendsto q u hq
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn ht, ?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht

theorem hinge_integrableOn (q u : ℝ) (hq : 0 < q) :
    IntegrableOn (fun h : ℝ => q ^ 2 * Real.exp (q * h) * hinge u h)
      (Iic u) realLaw := by
  rw [realLaw_eq_volume]
  have hr := (reflected_integral q u hq).1
  rw [realLaw_eq_volume] at hr
  have hi := (integrableOn_Iic_iff_integrableOn_Iio).2 hr.comp_neg_Iio
  refine hi.congr_fun ?_ measurableSet_Iic
  intro h hh
  change h ≤ u at hh
  simp only [hinge]
  rw [max_eq_left (sub_nonneg.mpr hh)]
  simp only [neg_mul_neg, sub_eq_add_neg]

theorem hinge_integral (q u : ℝ) (hq : 0 < q) :
    (∫ h in Iic u, q ^ 2 * Real.exp (q * h) * hinge u h ∂realLaw) =
      Real.exp (q * u) := by
  rw [realLaw_eq_volume]
  have hr := (reflected_integral q u hq).2
  rw [realLaw_eq_volume] at hr
  rw [← integral_comp_neg_Iic u] at hr
  convert hr using 1
  apply setIntegral_congr_fun measurableSet_Iic
  intro h hh
  change h ≤ u at hh
  simp only [hinge]
  rw [max_eq_left (sub_nonneg.mpr hh)]
  simp only [neg_mul_neg, sub_eq_add_neg]

theorem HingeExponentialIntegralStatement_holds :
    SFLean.Full.Thermal.Sandwich.HingeExponentialIntegralStatement := by
  intro q u hq
  have hs : Function.support
      (fun h : ℝ => ENNReal.ofReal (q ^ 2 * Real.exp (q * h) * hinge u h)) ⊆ Iic u := by
    apply Function.support_subset_iff'.2
    intro h hh
    change ¬h ≤ u at hh
    have hu : u ≤ h := (lt_of_not_ge hh).le
    simp only [hinge, max_eq_right (sub_nonpos.mpr hu), mul_zero, ENNReal.ofReal_zero]
  rw [← setLIntegral_eq_of_support_subset hs]
  rw [← ofReal_integral_eq_lintegral_ofReal (hinge_integrableOn q u hq)
    (Eventually.of_forall (fun h =>
      mul_nonneg (mul_nonneg (sq_nonneg q) (Real.exp_pos _).le) (le_max_right _ _)))]
  rw [hinge_integral q u hq]

end SFLean.Full.W.SDX031
