module

public import SFLean.W.THW021.ScalarInjectivity
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CRM20
open SFLean.Full.Thermal.Energy

theorem real_lipschitz_ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : E) :
    (∫ x, φ x * fderiv ℝ f x v ∂μ) =
      -(∫ x, fderiv ℝ φ x v * f x ∂μ) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  have he := hf.integral_lineDeriv_mul_eq (μ := μ) hC hc v
  have hleft : (fun x => φ x * fderiv ℝ f x v) =ᵐ[μ]
      (fun x => lineDeriv ℝ f x v * φ x) := by
    filter_upwards [hf.ae_differentiableAt (μ := μ)] with x hx
    rw [hx.lineDeriv_eq_fderiv]
    ring
  have hright : (fun x => lineDeriv ℝ φ x (-v) * f x) =
      (fun x => -(fderiv ℝ φ x v * f x)) := by
    funext x
    rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv, map_neg, neg_mul]
  rw [integral_congr_ae hleft, he, hright, integral_neg]

theorem complex_lipschitz_ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℂ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : E) :
    (∫ x, φ x • fderiv ℝ f x v ∂μ) =
      -(∫ x, fderiv ℝ φ x v • f x ∂μ) := by
  have hd : AEStronglyMeasurable (fun x => fderiv ℝ f x v) μ :=
    (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  have hb (x) : ‖fderiv ℝ f x v‖ ≤ (K : ℝ)*‖v‖ :=
    ((fderiv ℝ f x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  have hi : Integrable (fun x => φ x • fderiv ℝ f x v) μ :=
    (hφ.continuous.integrable_of_hasCompactSupport hc).smul_bdd _ hd (Eventually.of_forall hb)
  have hj : Integrable (fun x => fderiv ℝ φ x v • f x) μ :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul hf.continuous).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).smul_right
  have hpr := real_lipschitz_ibp μ (Complex.reCLM.lipschitzWith.comp hf) φ hφ hc v
  have hpi := real_lipschitz_ibp μ (Complex.imCLM.lipschitzWith.comp hf) φ hφ hc v
  have he : ∀ᵐ x ∂μ,
      fderiv ℝ (fun x => (f x).re) x v = (fderiv ℝ f x v).re ∧
      fderiv ℝ (fun x => (f x).im) x v = (fderiv ℝ f x v).im := by
    filter_upwards [hf.ae_differentiableAt (μ := μ)] with x hx
    constructor
    · exact congrArg (fun A : E →L[ℝ] ℝ => A v)
        (Complex.reCLM.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
    · exact congrArg (fun A : E →L[ℝ] ℝ => A v)
        (Complex.imCLM.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  apply Complex.ext
  · rw [Complex.neg_re]
    change Complex.reCLM _ = -Complex.reCLM _
    rw [← Complex.reCLM.integral_comp_comm hi, ← Complex.reCLM.integral_comp_comm hj]
    calc
      _ = ∫ x, φ x * fderiv ℝ (fun x => (f x).re) x v ∂μ := by
        apply integral_congr_ae
        filter_upwards [he] with x hx
        simp only [map_smul, smul_eq_mul]
        change φ x * (fderiv ℝ f x v).re = _
        rw [hx.1]
      _ = _ := by simpa only [map_smul, smul_eq_mul, Function.comp_def, Complex.reCLM_apply] using hpr
  · rw [Complex.neg_im]
    change Complex.imCLM _ = -Complex.imCLM _
    rw [← Complex.imCLM.integral_comp_comm hi, ← Complex.imCLM.integral_comp_comm hj]
    calc
      _ = ∫ x, φ x * fderiv ℝ (fun x => (f x).im) x v ∂μ := by
        apply integral_congr_ae
        filter_upwards [he] with x hx
        simp only [map_smul, smul_eq_mul]
        change φ x * (fderiv ℝ f x v).im = _
        rw [hx.2]
      _ = _ := by simpa only [map_smul, smul_eq_mul, Function.comp_def, Complex.imCLM_apply] using hpi

end SFLean.Full.W.CRM20
