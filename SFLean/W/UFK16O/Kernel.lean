module

public import SFLean.W.UFK14.EuclideanFieldSymmetry
public import SFLean.W.UFK12S.KernelMass
public import SFLean.W.UFK15S.Gaussian
public import SFLean.W.HFKA02.Carrier

@[expose] public section

/-! Facts about the zero-potential kernel for arbitrary positive rates and open sets. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK16O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The zero-potential kernel with arbitrary rates. -/
abbrev zk (κ : ι → ℝ) (G : Set (Euclidean ι)) (τ : Duration) :
    Euclidean ι → Euclidean ι → ℂ :=
  euclideanKernel ι κ G (fun _ => 0) τ

omit [DecidableEq ι] in
theorem noiseLaw_probability : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
  unfold bridgeNoiseLaw noiseLaw
  infer_instance

omit [DecidableEq ι] in
theorem euclideanLaw_sigmaFinite : SigmaFinite (euclideanLaw ι) := by
  unfold euclideanLaw
  infer_instance

omit [DecidableEq ι] in
theorem gaussianDensity_symm (κ : ι → ℝ) (τ : Duration) (x y : Euclidean ι) :
    gaussianDensity ι κ τ x y = gaussianDensity ι κ τ y x := by
  simp only [gaussianDensity, sub_sq_comm]

theorem gaussianDensity_lintegral_left (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (τ : Duration)
    (y : Euclidean ι) :
    ∫⁻ x, ENNReal.ofReal (gaussianDensity ι κ τ x y) ∂euclideanLaw ι = 1 := by
  simpa only [gaussianDensity_symm κ τ _ y] using
    UFK15S.gaussianDensity_lintegral κ hκ τ y

omit [DecidableEq ι] in
theorem measurable_gauss (κ : ι → ℝ) (τ : Duration) :
    Measurable (fun z : Euclidean ι × Euclidean ι =>
      ENNReal.ofReal (gaussianDensity ι κ τ z.1 z.2)) :=
  (HFKA03.gaussianDensity_continuous κ τ).measurable.ennreal_ofReal

omit [DecidableEq ι] in
theorem measurable_gauss_left (κ : ι → ℝ) (τ : Duration) (z : Euclidean ι) :
    Measurable (fun y => ENNReal.ofReal (gaussianDensity ι κ τ z y)) :=
  ((HFKA03.gaussianDensity_continuous κ τ).comp (Continuous.prodMk_right z)).measurable.ennreal_ofReal

omit [DecidableEq ι] in
theorem measurable_gauss_right (κ : ι → ℝ) (τ : Duration) (y : Euclidean ι) :
    Measurable (fun x => ENNReal.ofReal (gaussianDensity ι κ τ x y)) :=
  ((HFKA03.gaussianDensity_continuous κ τ).comp (Continuous.prodMk_left y)).measurable.ennreal_ofReal

theorem zk_measurable (κ : ι → ℝ) {G : Set (Euclidean ι)} (hG : IsOpen G) (τ : Duration) :
    Measurable (fun z : Euclidean ι × Euclidean ι => zk κ G τ z.1 z.2) :=
  UFK12S.euclideanKernel_measurable κ hG (fun _ => 0) measurable_const 0 (by simp) τ

theorem zk_symm (κ : ι → ℝ) {G : Set (Euclidean ι)} (hG : IsOpen G) (τ : Duration)
    (x y : Euclidean ι) : zk κ G τ x y = zk κ G τ y x :=
  UFK14.euclideanKernel_symmetric κ τ G hG (fun _ => 0) measurable_const 0 (by simp) x y

theorem zk_re_nonneg (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι)) (τ : Duration)
    (x y : Euclidean ι) : 0 ≤ (zk κ G τ x y).re :=
  UFK12S.euclideanKernel_re_nonneg κ hκ G (fun _ => 0) τ x y

omit [DecidableEq ι] in
theorem zk_eq_ofReal (κ : ι → ℝ) (G : Set (Euclidean ι)) (τ : Duration)
    (x y : Euclidean ι) : zk κ G τ x y = ((zk κ G τ x y).re : ℂ) := rfl

theorem zk_norm_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (τ : Duration) (x y : Euclidean ι) :
    ‖zk κ G τ x y‖ ≤ gaussianDensity ι κ τ x y := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := noiseLaw_probability
  have hp := HFKA.measurable_euclideanBridgePath ι κ τ x y
  have hle := HFKA.bridgeWeight_integral_le (bridgeNoiseLaw ι) G hG (fun _ => 0)
    measurable_const 0 (by simp) τ _ hp
  simp only [zero_mul, Real.exp_zero] at hle
  have hnon : 0 ≤ ∫ ω, pathWeight G (fun _ => 0) τ
      (bridgePoint ι κ τ x y ω) ∂bridgeNoiseLaw ι :=
    integral_nonneg fun _ => HFKA.pathWeight_nonneg _ _ _ _
  have hg := HFKA.gaussianDensity_nonneg ι κ hκ τ x y
  change ‖((gaussianDensity ι κ τ x y *
    ∫ ω, pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y ω)
      ∂bridgeNoiseLaw ι : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg hnon)]
  simpa only [mul_one, HFKA.euclideanBridgePath, ContinuousMap.coe_mk] using
    mul_le_mul_of_nonneg_left hle hg

omit [Fintype ι] [DecidableEq ι] in
theorem bridgePoint_zero (κ : ι → ℝ) (τ : Duration) (x y : Euclidean ι)
    (ω : ι → Noise) : bridgePoint ι κ τ x y ω (0 : Time) = x := by
  ext i
  simp [bridgePoint, OAIBridge.bridge_correspondence.1,
    OAI.HardSphere.Wiener.bridge_at_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem bridgePoint_one (κ : ι → ℝ) (τ : Duration) (x y : Euclidean ι)
    (ω : ι → Noise) : bridgePoint ι κ τ x y ω (1 : Time) = y := by
  ext i
  simp [bridgePoint, OAIBridge.bridge_correspondence.1,
    OAI.HardSphere.Wiener.bridge_at_one]

omit [DecidableEq ι] in
theorem zk_zero_left (κ : ι → ℝ) (G : Set (Euclidean ι)) (τ : Duration)
    (x y : Euclidean ι) (hx : x ∉ G) : zk κ G τ x y = 0 := by
  have hw (ω : ι → Noise) :
      pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y ω) = 0 := by
    apply if_neg
    intro h
    exact hx (bridgePoint_zero κ τ x y ω ▸ h (0 : Time))
  simp only [zk, euclideanKernel, hw, integral_zero, mul_zero, Complex.ofReal_zero]

omit [DecidableEq ι] in
theorem zk_zero_right (κ : ι → ℝ) (G : Set (Euclidean ι)) (τ : Duration)
    (x y : Euclidean ι) (hy : y ∉ G) : zk κ G τ x y = 0 := by
  have hw (ω : ι → Noise) :
      pathWeight G (fun _ => 0) τ (bridgePoint ι κ τ x y ω) = 0 := by
    apply if_neg
    intro h
    exact hy (bridgePoint_one κ τ x y ω ▸ h (1 : Time))
  simp only [zk, euclideanKernel, hw, integral_zero, mul_zero, Complex.ofReal_zero]

end SFLean.Full.W.UFK16O
