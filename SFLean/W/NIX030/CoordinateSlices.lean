module

public import SFLean.W.NIX030.CoordinateGeometry
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.NIX030
open SFLean.Full.Operators SFLean.Full.Normal

theorem slice_lipschitz (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (Z : Configuration n L) (p : Direction n) :
    LipschitzWith K (fun t => f (coordinateShift n L Z p t)) := by
  simpa only [mul_one, Function.comp_def] using hf.comp (coordinateShift_lipschitz n L Z p)

theorem sliceDerivative_measurable (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (hf : Continuous f) (p : Direction n) : Measurable (sliceDerivative n L f p) := by
  have hG : Continuous (fun q : Configuration n L × ℝ => f (coordinateShift n L q.1 p q.2)) :=
    hf.comp (coordinateShift_continuous n L p)
  exact (measurable_deriv_with_param
    (f := fun Z t => f (coordinateShift n L Z p t)) hG).comp
      (measurable_id.prodMk measurable_const)

theorem sliceDerivative_norm_le (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (p : Direction n) (Z : Configuration n L) :
    ‖sliceDerivative n L f p Z‖ ≤ K :=
  norm_deriv_le_of_lipschitz (slice_lipschitz n L f K hf Z p)

theorem slice_ae_differentiable (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (p : Direction n) :
    ∀ᵐ Z ∂torusLaw n L, DifferentiableAt ℝ (fun t => f (coordinateShift n L Z p t)) 0 := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  haveI := torusLaw_finite n L
  haveI : IsAddHaarMeasure realLebesgue := by unfold realLebesgue; infer_instance
  haveI : SigmaFinite realLebesgue := by unfold realLebesgue; infer_instance
  let G : Configuration n L → ℝ → ℂ := fun Z t => f (coordinateShift n L Z p t)
  have hG : Continuous G.uncurry := hf.continuous.comp (coordinateShift_continuous n L p)
  have hm := measurableSet_of_differentiableAt_with_param ℝ hG
  have htime : ∀ᵐ Z ∂torusLaw n L, ∀ᵐ t ∂realLebesgue, DifferentiableAt ℝ (G Z) t := by
    apply Eventually.of_forall
    intro Z
    exact (slice_lipschitz n L f K hf Z p).ae_differentiableAt
  obtain ⟨t, ht⟩ := ((ae_ae_comm hm).mp htime).exists
  have hshift : ∀ᵐ Z ∂torusLaw n L,
      DifferentiableAt ℝ (G (coordinateShift n L Z p t)) 0 := by
    filter_upwards [ht] with Z hZ
    have hZ' : DifferentiableAt ℝ (G Z) (t + 0) := by simpa using hZ
    convert hZ'.comp 0 (differentiableAt_id.const_add t) using 1
    ext s
    exact congrArg f (coordinateShift_add n L Z p t s)
  have hm0 : MeasurableSet {Z | DifferentiableAt ℝ (G Z) 0} :=
    hm.preimage (measurable_id.prodMk measurable_const)
  have hp := coordinateShift_preserving n L p t
  have h := (ae_map_iff hp.measurable.aemeasurable hm0).mpr hshift
  rwa [hp.map_eq] at h

theorem slice_ae_hasDerivAt (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (p : Direction n) :
    ∀ᵐ Z ∂torusLaw n L,
      HasDerivAt (fun t => f (coordinateShift n L Z p t)) (sliceDerivative n L f p Z) 0 := by
  filter_upwards [slice_ae_differentiable n L f K hf p] with Z hZ
  exact hZ.hasDerivAt

theorem sliceDerivative_mul_integrable (n : ℕ) (L : Length) (f g : Configuration n L → ℂ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (hg : Integrable g (torusLaw n L)) (p : Direction n) :
    Integrable (fun Z => sliceDerivative n L f p Z * g Z) (torusLaw n L) :=
  hg.bdd_mul (sliceDerivative_measurable n L f hf.continuous p).aestronglyMeasurable
    (.of_forall (sliceDerivative_norm_le n L f K hf p))

theorem slice_quotient_norm_le (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (p : Direction n) (Z : Configuration n L) (t : ℝ) :
    ‖t⁻¹ • (f (coordinateShift n L Z p t) - f Z)‖ ≤ K := by
  by_cases ht : t = 0
  · subst t
    simpa using K.coe_nonneg
  have h := (slice_lipschitz n L f K hf Z p).norm_sub_le t 0
  simp only [coordinateShift_zero, sub_zero, Real.norm_eq_abs] at h
  calc
    ‖t⁻¹ • (f (coordinateShift n L Z p t) - f Z)‖ =
        |t|⁻¹ * ‖f (coordinateShift n L Z p t) - f Z‖ := by simp [norm_smul]
    _ ≤ |t|⁻¹ * ((K : ℝ) * |t|) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = K := by rw [mul_comm (K : ℝ), ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

theorem slice_quotient_limit (n : ℕ) (L : Length) (f g : Configuration n L → ℂ)
    (K : ℝ≥0) (hf : LipschitzWith K f) (hg : Integrable g (torusLaw n L)) (p : Direction n) :
    Tendsto (fun t : ℝ => ∫ Z, (t⁻¹ • (f (coordinateShift n L Z p t) - f Z)) * g Z
      ∂torusLaw n L) (𝓝[>] 0)
        (𝓝 (∫ Z, sliceDerivative n L f p Z * g Z ∂torusLaw n L)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun Z => (K : ℝ) * ‖g Z‖)
  · filter_upwards with t
    apply AEStronglyMeasurable.mul ?_ hg.aestronglyMeasurable
    apply aestronglyMeasurable_const.fun_smul
    apply AEStronglyMeasurable.sub ?_ hf.continuous.aestronglyMeasurable
    exact (hf.continuous.comp ((coordinateShift_continuous n L p).comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · filter_upwards with t
    filter_upwards with Z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (slice_quotient_norm_le n L f K hf p Z t) (norm_nonneg _)
  · exact hg.norm.const_mul _
  · filter_upwards [slice_ae_hasDerivAt n L f K hf p] with Z hZ
    simpa only [coordinateShift_zero, zero_add] using hZ.tendsto_slope_zero_right.mul
      (tendsto_const_nhds (x := g Z))

end SFLean.Full.W.NIX030
