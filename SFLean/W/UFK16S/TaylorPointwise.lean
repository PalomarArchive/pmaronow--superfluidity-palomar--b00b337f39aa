module

public import SFLean.Full.Contrib.UFK16S.Moments

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK16S
open Contrib.BHYP Contrib.UFK16S

theorem pathTaylor_error_survival {X : Type} (G : Set X) (V : X → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration)
    (p : Defs.Paths.Time → X) (hi : Integrable (fun s => V (p s)) Fix2.OP.timeLaw)
    (hsmall : M*t.val ≤ 1) :
    |pathWeight G V t p - pathWeight G (fun _ => 0) t p -
      HFKA05.pathMomentTerm G V t 1 p| ≤
        (M*t.val)^2 * pathWeight G (fun _ => 0) t p := by
  by_cases hs : ∀ s, p s ∈ G
  · simpa only [HFKA.pathWeight_zero, if_pos hs, mul_one] using
      HFKA05.pathWeight_firstOrder_error G V M hM hb t p hi hsmall
  · simp only [pathWeight, HFKA05.pathMomentTerm, if_neg hs, sub_self, abs_zero,
      mul_zero, le_refl]

theorem taylorRemainderKernel_norm_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration) (hsmall : M*t.val ≤ 1)
    (x y : Euclidean ι) :
    ‖taylorRemainderKernel ι κ G V t x y‖ ≤
      (M*t.val)^2 * ‖euclideanKernel ι κ G (fun _ => 0) t x y‖ := by
  let μ := bridgeNoiseLaw ι
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, bridgeNoiseLaw, Defs.Paths.noiseLaw]
    infer_instance
  let p := HFKA.euclideanBridgePath ι κ t x y
  have hp : Measurable p := HFKA.measurable_euclideanBridgePath ι κ t x y
  let w := fun ω => pathWeight G V t (p ω)
  let w₀ := fun ω => pathWeight G (fun _ => 0) t (p ω)
  let j := fun ω => HFKA05.pathMomentTerm G V t 1 (p ω)
  have hw : Integrable w μ := HFKA.bridgeWeight_integrable μ G hG V hV M hb t p hp
  have hw₀ : Integrable w₀ μ :=
    HFKA.bridgeWeight_integrable μ G hG (fun _ => 0) measurable_const 0 (by simp) t p hp
  have hj : Integrable j μ := HFKA05.bridgeMoment_integrable μ G hG V hV M hM hb t p hp 1
  have hr : Integrable (fun ω => w ω - w₀ ω - j ω) μ := (hw.sub hw₀).sub hj
  have hnorm : |∫ ω, w ω - w₀ ω - j ω ∂μ| ≤
      (M*t.val)^2 * ∫ ω, w₀ ω ∂μ := by
    calc
      _ ≤ ∫ ω, ‖w ω - w₀ ω - j ω‖ ∂μ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun ω => w ω - w₀ ω - j ω) (μ := μ))
      _ ≤ ∫ ω, (M*t.val)^2 * w₀ ω ∂μ := by
        apply integral_mono_ae hr.norm (hw₀.const_mul _)
        exact Eventually.of_forall fun ω => pathTaylor_error_survival G V M hM hb t
          (p ω) (HFKA.timePotential_integrable V hV M hb (p ω)
            (p ω).continuous.measurable) hsmall
      _ = _ := integral_const_mul _ _
  have hgauss : 0 ≤ gaussianDensity ι κ t x y := HFKA.gaussianDensity_nonneg ι κ hκ t x y
  have hw₀non : 0 ≤ ∫ ω, w₀ ω ∂μ :=
    integral_nonneg fun ω => HFKA.pathWeight_nonneg G (fun _ => 0) t (p ω)
  have heq : taylorRemainderKernel ι κ G V t x y =
      (gaussianDensity ι κ t x y : ℂ) *
        ((∫ ω, w ω - w₀ ω - j ω ∂μ : ℝ) : ℂ) := by
    rw [integral_sub (f := fun ω => w ω - w₀ ω) (hw.sub hw₀) hj,
      integral_sub hw hw₀]
    simp only [taylorRemainderKernel, euclideanKernel, firstMomentKernel,
      Complex.ofReal_sub, Complex.ofReal_mul]
    change _ = (gaussianDensity ι κ t x y : ℂ) *
      (((∫ ω, pathWeight G V t (bridgePoint ι κ t x y ω) ∂bridgeNoiseLaw ι : ℝ) : ℂ) -
        ((∫ ω, pathWeight G (fun _ => 0) t (bridgePoint ι κ t x y ω)
          ∂bridgeNoiseLaw ι : ℝ) : ℂ) -
        ((∫ ω, HFKA05.pathMomentTerm G V t 1 (bridgePoint ι κ t x y ω)
          ∂bridgeNoiseLaw ι : ℝ) : ℂ))
    ring
  have hzero : ‖euclideanKernel ι κ G (fun _ => 0) t x y‖ =
      gaussianDensity ι κ t x y * ∫ ω, w₀ ω ∂μ := by
    change ‖((gaussianDensity ι κ t x y * ∫ ω, w₀ ω ∂μ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hgauss hw₀non)]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hgauss,
    Complex.norm_real, Real.norm_eq_abs, hzero]
  calc
    gaussianDensity ι κ t x y * |∫ ω, w ω - w₀ ω - j ω ∂μ| ≤
        gaussianDensity ι κ t x y * ((M*t.val)^2 * ∫ ω, w₀ ω ∂μ) :=
      mul_le_mul_of_nonneg_left hnorm hgauss
    _ = _ := by ring

end SFLean.Full.W.UFK16S
