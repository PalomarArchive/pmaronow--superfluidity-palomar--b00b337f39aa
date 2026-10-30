module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.AMM25

theorem normalized_density_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {D : Ω → ℝ≥0∞} {Z : ℝ≥0∞}
    (hZ : (∫⁻ x, D x ∂μ) = Z) (h0 : Z ≠ 0) (hfin : Z ≠ ⊤) :
    IsProbabilityMeasure (μ.withDensity (fun x => Z⁻¹ * D x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr h0), hZ,
    ENNReal.inv_mul_cancel h0 hfin]

theorem normalized_density_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {D : Ω → ℝ≥0∞} (hD : Measurable D) {Z : ℝ≥0∞}
    (hZ : Z ≠ 0) (_hfin : Z ≠ ⊤) {F : Ω → ℝ}
    (hF : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    (hFi : Integrable F (μ.withDensity (fun y => Z⁻¹ * D y))) :
    (∫ x, F x ∂μ.withDensity (fun y => Z⁻¹ * D y)) =
      (∫⁻ x, ENNReal.ofReal (F x) * D x ∂μ).toReal / Z.toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    hFi.aestronglyMeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (hD.const_mul _) hF.ennreal_ofReal]
  simp only [Pi.mul_apply]
  simp_rw [mul_assoc, mul_comm (D _) (ENNReal.ofReal _)]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hZ)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

theorem bounded_exp_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {M : ℝ} (h0 : ∀ x, 0 ≤ X x) (hM : ∀ x, X x ≤ M) (v : ℝ) :
    Integrable (fun x => Real.exp (v * X x)) μ := by
  apply Integrable.of_bound (hX.const_mul v).exp.aestronglyMeasurable
    (Real.exp (|v| * M))
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self v) (h0 x)).trans
    (mul_le_mul_of_nonneg_left (hM x) (abs_nonneg v))

theorem bounded_log_laplace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {M : ℝ} (h0 : ∀ x, 0 ≤ X x) (hM : ∀ x, X x ≤ M) (b u : ℝ)
    (hp : 0 < (∫⁻ x, ENNReal.ofReal (Real.exp (b * u * X x)) ∂μ))
    (hfin : (∫⁻ x, ENNReal.ofReal (Real.exp (b * u * X x)) ∂μ) ≠ ⊤) :
    HasDerivAt (fun v => Real.log
      (∫⁻ x, ENNReal.ofReal (Real.exp (b * v * X x)) ∂μ).toReal)
      (b * (∫⁻ x, ENNReal.ofReal (X x) *
          ENNReal.ofReal (Real.exp (b * u * X x)) ∂μ).toReal /
        (∫⁻ x, ENNReal.ofReal (Real.exp (b * u * X x)) ∂μ).toReal) u := by
  have heq : ProbabilityTheory.integrableExpSet X μ = univ := by
    ext v
    simp only [mem_univ, iff_true]
    exact bounded_exp_integrable μ hX h0 hM v
  have hm := ProbabilityTheory.hasDerivAt_mgf
    (μ := μ) (X := X) (t := b * u) (by rw [heq, interior_univ]; trivial)
  have hpart (v : ℝ) :
      ProbabilityTheory.mgf X μ (b * v) =
        (∫⁻ x, ENNReal.ofReal (Real.exp (b * v * X x)) ∂μ).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (Real.exp_pos _).le)
      (bounded_exp_integrable μ hX h0 hM (b * v)).aestronglyMeasurable
  have hweighted : Integrable (fun x => X x * Real.exp (b * u * X x)) μ := by
    apply (bounded_exp_integrable μ hX h0 hM (b * u)).bdd_mul
      (c := M) hX.aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using hM x
  have hins : (∫ x, X x * Real.exp (b * u * X x) ∂μ) =
      (∫⁻ x, ENNReal.ofReal (X x) *
        ENNReal.ofReal (Real.exp (b * u * X x)) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg (h0 x) (Real.exp_pos _).le)
      hweighted.aestronglyMeasurable]
    simp only [ENNReal.ofReal_mul (h0 _)]
  have hn : ProbabilityTheory.mgf X μ (b * u) ≠ 0 := by
    rw [hpart u]
    exact ne_of_gt (ENNReal.toReal_pos hp.ne' hfin)
  have hh := (hm.comp u ((hasDerivAt_id u).const_mul b)).log hn
  simp only [Function.comp_def] at hh
  simp_rw [hpart, hins] at hh
  simpa only [mul_comm b, one_mul] using hh

end SFLean.Full.W.AMM25
