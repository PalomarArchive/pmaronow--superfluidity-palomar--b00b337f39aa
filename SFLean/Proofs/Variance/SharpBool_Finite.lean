module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Finiteness
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Explicit two-point probability laws for the sharp finite model. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

def sharpBase {X : Type} [MeasurableSpace X] (a b : X) : Measure X :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b

def sharpTilt {X : Type} [MeasurableSpace X] (a b : X) : Measure X :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac a + (3 / 4 : ℝ≥0∞) • Measure.dirac b

lemma sharpBase_probability {X : Type} [MeasurableSpace X] (a b : X) :
    IsProbabilityMeasure (sharpBase a b) := by
  constructor
  simp only [sharpBase, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

lemma sharpTilt_probability {X : Type} [MeasurableSpace X] (a b : X) :
    IsProbabilityMeasure (sharpTilt a b) := by
  constructor
  simp only [sharpTilt, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

lemma sharpBase_integral {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (f : X → ℝ) :
    ∫ x, f x ∂sharpBase a b = (f a + f b) / 2 := by
  rw [sharpBase, integral_add_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  · exact (integrable_dirac (by simp)).smul_measure (by finiteness)
  · exact (integrable_dirac (by simp)).smul_measure (by finiteness)

lemma sharpTilt_integral {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (f : X → ℝ) :
    ∫ x, f x ∂sharpTilt a b = f a / 4 + 3 * f b / 4 := by
  rw [sharpTilt, integral_add_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  · exact (integrable_dirac (by simp)).smul_measure (by finiteness)
  · exact (integrable_dirac (by simp)).smul_measure (by finiteness)

open Classical in
lemma sharpTilt_density {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (hab : a ≠ b) :
    sharpTilt a b = (sharpBase a b).withDensity
      (fun x => if x = b then (3 / 2 : ℝ≥0∞) else 1 / 2) := by
  classical
  simp only [sharpBase, sharpTilt, withDensity_add_measure,
    withDensity_smul_measure, dirac_withDensity,
    ite_eq_right hab, smul_smul]
  congr 1 <;> congr 1 <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;> norm_num

lemma sharpTilt_ac {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (hab : a ≠ b) : sharpTilt a b ≪ sharpBase a b := by
  rw [sharpTilt_density a b hab]
  exact withDensity_absolutelyContinuous _ _

lemma sharpTilt_chiSq {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (hab : a ≠ b) : chiSq (sharpTilt a b) (sharpBase a b) = 1 / 4 := by
  classical
  have := sharpBase_probability a b
  have hd := sharpTilt_density a b hab
  have hL : Measurable (fun x => if x = b then (3 / 2 : ℝ≥0∞) else 1 / 2) := by
    exact measurable_const.ite (measurableSet_singleton b) measurable_const
  rw [chiSq, ite_eq_left (sharpTilt_ac a b hab)]
  have h := Measure.rnDeriv_withDensity (sharpBase a b) hL
  rw [← hd] at h
  calc
    _ = ∫⁻ x, ENNReal.ofReal (((if x = b then (3 / 2 : ℝ≥0∞)
        else 1 / 2).toReal - 1) ^ 2) ∂sharpBase a b := by
      apply lintegral_congr_ae
      filter_upwards [h] with x hx
      rw [hx]
    _ = 1 / 4 := by
      simp only [sharpBase, lintegral_add_measure, lintegral_smul_measure,
        smul_eq_mul, lintegral_dirac]
      norm_num [hab]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num

lemma boolLaw_probability : IsProbabilityMeasure boolLaw := sharpBase_probability false true

lemma boolAccepted_subprob : IsSubProbKernel boolAccepted := by
  intro b
  cases b <;> norm_num [boolAccepted, Kernel.piecewise_apply]

lemma bool_completed_image : completion boolAccepted ∘ₘ boolLaw = sharpTilt false true := by
  rw [boolLaw, Measure.comp_add, Measure.comp_smul, Measure.comp_smul]
  simp only [Measure.dirac_bind (completion boolAccepted).measurable]
  apply Measure.ext_of_singleton
  intro b
  cases b <;> norm_num [completion, boolAccepted, Kernel.piecewise_apply,
    sharpTilt, Measure.add_apply, Measure.smul_apply, ← add_div] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    try rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  all_goals norm_num

lemma bool_variance : variance boolObservable boolLaw = 1 / 4 := by
  have := boolLaw_probability
  rw [variance_eq_integral (by fun_prop : AEMeasurable boolObservable boolLaw)]
  change (∫ b, (boolObservable b - ∫ c, boolObservable c ∂sharpBase false true) ^ 2
    ∂sharpBase false true) = _
  rw [sharpBase_integral, sharpBase_integral]
  norm_num [boolObservable]

end SFLean.Variance
