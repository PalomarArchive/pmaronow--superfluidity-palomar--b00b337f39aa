module

public import SFLean.Full.Thermal.Energy.Foundations
public import SFLean.W.THW020.Multiplication

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace SFLean.Full.W.THW020
open SFLean.Full.Thermal.Energy

theorem particleSum_measurable {j : ℕ} {W : Point → ℝ} (hW : Measurable W) :
    Measurable (particleSum (j := j) W) := by
  apply Finset.measurable_sum
  intro i _
  exact hW.comp (measurable_pi_apply i)

theorem particleSum_bounds {j : ℕ} {W : Point → ℝ} {M : ℝ}
    (hW : ∀ x, 0 ≤ W x) (hM : ∀ x, W x ≤ M) (X : Config j) :
    0 ≤ particleSum W X ∧ particleSum W X ≤ (j : ℝ) * M := by
  constructor
  · exact Finset.sum_nonneg fun i _ => hW (X i)
  · calc
      particleSum W X ≤ ∑ _ : Fin j, M := Finset.sum_le_sum fun i _ => hM (X i)
      _ = (j : ℝ) * M := by simp

theorem field_inner_integrable {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) (u v : Scalar g j) :
    Integrable (fun X => (particleSum W X : ℂ) * inner ℂ (v X) (u X)) (configLaw g j) := by
  obtain ⟨M, _, hM⟩ := hW.2
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) v u).bdd_mul (c := (j : ℝ) * M)
    (Complex.measurable_ofReal.comp (particleSum_measurable hW.1)).aestronglyMeasurable
  exact Eventually.of_forall fun X => by
    change ‖(particleSum W X : ℂ)‖ ≤ (j : ℝ) * M
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (particleSum_bounds (fun x => (hM x).1) (fun x => (hM x).2) X).1]
    exact (particleSum_bounds (fun x => (hM x).1) (fun x => (hM x).2) X).2

theorem fieldPairIntegrability : FieldPairIntegrabilityStatement := by
  intro g j W hW u v
  simpa only [RCLike.inner_apply', starRingEnd_apply, mul_assoc] using
    field_inner_integrable hW u.1 v.1

def shiftWeight (j : ℕ) (W : Point → ℝ) (M : ℝ) (X : Config j) : ℝ :=
  (j : ℝ) * M - particleSum W X

theorem shiftWeight_measurable {j : ℕ} {W : Point → ℝ} (hW : Measurable W) (M : ℝ) :
    Measurable (shiftWeight j W M) :=
  measurable_const.sub (particleSum_measurable hW)

theorem shiftWeight_nonneg {j : ℕ} {W : Point → ℝ} {M : ℝ}
    (hW : boundedField W) (hM : ∀ x, W x ≤ M) (X : Config j) :
    0 ≤ shiftWeight j W M X := by
  obtain ⟨B, _, hB⟩ := hW.2
  exact sub_nonneg.mpr (particleSum_bounds (fun x => (hB x).1) hM X).2

theorem shiftWeight_bound {j : ℕ} {W : Point → ℝ} {M : ℝ}
    (hW : boundedField W) (hM : ∀ x, W x ≤ M) (X : Config j) :
    |shiftWeight j W M X| ≤ (j : ℝ) * M := by
  rw [abs_of_nonneg (shiftWeight_nonneg hW hM X)]
  obtain ⟨B, _, hB⟩ := hW.2
  exact sub_le_self _ (particleSum_bounds (fun x => (hB x).1) hM X).1

def shiftMultiplier (g : Geometry) (j : ℕ) (W : Point → ℝ) (M : ℝ)
    (hW : boundedField W) (hM : ∀ x, W x ≤ M) : Scalar g j →L[ℂ] Scalar g j :=
  boundedMultiplier (configLaw g j) (shiftWeight j W M)
    (shiftWeight_measurable hW.1 M) ((j : ℝ) * M) (shiftWeight_bound hW hM)

theorem shiftMultiplier_isPositive (g : Geometry) (j : ℕ) (W : Point → ℝ) (M : ℝ)
    (hW : boundedField W) (hM : ∀ x, W x ≤ M) :
    (shiftMultiplier g j W M hW hM).IsPositive :=
  boundedMultiplier_isPositive _ _ _ _ _ (shiftWeight_nonneg hW hM)

theorem shiftMultiplier_inner {g : Geometry} {j : ℕ} {W : Point → ℝ} {M : ℝ}
    (hW : boundedField W) (hM : ∀ x, W x ≤ M) (u v : Scalar g j) :
    inner ℂ v (shiftMultiplier g j W M hW hM u) =
      (((j : ℝ) * M : ℝ) : ℂ) * inner ℂ v u -
        ∫ X, (particleSum W X : ℂ) * star (v X) * u X ∂configLaw g j := by
  rw [shiftMultiplier, boundedMultiplier_inner]
  have heq : (fun X => (shiftWeight j W M X : ℂ) * inner ℂ (v X) (u X)) =
      (fun X => ((((j : ℝ) * M : ℝ) : ℂ) * inner ℂ (v X) (u X) -
        (particleSum W X : ℂ) * inner ℂ (v X) (u X))) := by
    funext X
    simp only [shiftWeight, Complex.ofReal_sub]
    ring
  rw [heq, integral_sub ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ) v u).const_mul _)
    (field_inner_integrable hW u v), integral_const_mul, ← MeasureTheory.L2.inner_def]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun X => by
    simp only [RCLike.inner_apply', starRingEnd_apply, mul_assoc]

end SFLean.Full.W.THW020
