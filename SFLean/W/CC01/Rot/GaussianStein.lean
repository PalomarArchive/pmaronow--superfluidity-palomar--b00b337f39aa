module

public import SFLean.Full.Contrib.CC01.Rot.EndpointIdentity
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic

/-- The normalized real Gaussian density, with its derivative. -/
theorem gaussian_density_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => (gaussianPDFReal 0 1 y : ℂ))
      (-(x : ℂ) * (gaussianPDFReal 0 1 x : ℂ)) x := by
  have hr : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    have h := (((hasDerivAt_pow 2 x).neg.div_const 2).exp.const_mul (Real.sqrt (2*Real.pi))⁻¹)
    convert h using 1
    · funext y
      simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
      rfl
    · simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
      norm_num
      ring
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg] using hr.ofReal_comp

theorem gaussian_density_first_integrable :
    Integrable (fun x : ℝ => x * gaussianPDFReal 0 1 x) (MeasureTheory.volume : Measure ℝ) := by
  have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)).const_mul
    (Real.sqrt (2*Real.pi))⁻¹
  convert h using 1
  funext x
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [show -(1/2 : ℝ)*x^2 = -x^2/2 by ring]
  ring

/-- Gaussian integration by parts for a bounded differentiable complex function. -/
theorem gaussian_stein {g g' : ℝ → ℂ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hgm : Measurable g')
    {B D : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (hD : ∀ x, ‖g' x‖ ≤ D) :
    (∫ x : ℝ, (x : ℂ) * g x ∂gaussianReal 0 1) =
      ∫ x : ℝ, g' x ∂gaussianReal 0 1 := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  let ρ := fun x : ℝ => (gaussianPDFReal 0 1 x : ℂ)
  have hρ : Integrable ρ (MeasureTheory.volume : Measure ℝ) :=
    (integrable_gaussianPDFReal 0 1).ofReal
  have hxρ : Integrable (fun x : ℝ => (x : ℂ)*ρ x) (MeasureTheory.volume : Measure ℝ) := by
    have h : Integrable (fun x : ℝ => ((x * gaussianPDFReal 0 1 x : ℝ) : ℂ))
        (MeasureTheory.volume : Measure ℝ) := gaussian_density_first_integrable.ofReal
    simpa only [Complex.ofReal_mul] using h
  have hi := hρ.mul_bdd hgm.aestronglyMeasurable (Eventually.of_forall hD)
  have hj := hxρ.mul_bdd hgc.aestronglyMeasurable (Eventually.of_forall hB)
  have hk := hρ.mul_bdd hgc.aestronglyMeasurable (Eventually.of_forall hB)
  have hneg : Integrable (fun x : ℝ => (-(x : ℂ)*ρ x)*g x)
      (MeasureTheory.volume : Measure ℝ) := by
    convert hj.neg using 1
    funext x
    change (-(x : ℂ)*ρ x)*g x = -((x : ℂ)*ρ x*g x)
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => gaussian_density_derivative x) (fun x _ => hg x) hi hneg hk
  have he : (∫ x : ℝ, ρ x*g' x ∂(MeasureTheory.volume : Measure ℝ)) =
      ∫ x : ℝ, (x : ℂ)*ρ x*g x ∂(MeasureTheory.volume : Measure ℝ) := by
    simpa only [neg_mul, integral_neg, neg_neg] using h
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal]
  rw [he]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp [ρ]; ring

theorem wiener_endpoint_law :
    HasLaw (fun w : C(Paths.Time, ℝ) => w Paths.oneTime) (gaussianReal 0 1) Paths.wiener := by
  have h := OAI.HardSphere.Wiener.path_eval_law Paths.oneTime
  have hm := Paths.measurable_wienerPath
  refine ⟨(ContinuousMap.measurable_eval Paths.oneTime).aemeasurable, ?_⟩
  rw [Paths.wiener, Measure.map_map (ContinuousMap.measurable_eval _) hm]
  rw [Paths.OAIBridge.wiener_correspondence.1, Paths.OAIBridge.wiener_correspondence.2.1]
  simpa only [Function.comp_def, Paths.oneTime, Real.toNNReal_one] using h.map_eq

theorem wiener_endpoint_stein {g g' : ℝ → ℂ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hgm : Measurable g')
    {B D : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (hD : ∀ x, ‖g' x‖ ≤ D) :
    (∫ w : C(Paths.Time, ℝ), (w Paths.oneTime : ℂ)*g (w Paths.oneTime) ∂Paths.wiener) =
      ∫ w : C(Paths.Time, ℝ), g' (w Paths.oneTime) ∂Paths.wiener := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have h1 := wiener_endpoint_law.integral_comp
    (f := fun x : ℝ => (x : ℂ)*g x)
    ((Complex.measurable_ofReal.mul hgc.measurable).aestronglyMeasurable)
  have h2 := wiener_endpoint_law.integral_comp hgm.aestronglyMeasurable
  simp only [Function.comp_def] at h1 h2
  exact h1.trans ((gaussian_stein hg hgm hB hD).trans h2.symm)

end SFLean.Full.W.CC01.Rot
