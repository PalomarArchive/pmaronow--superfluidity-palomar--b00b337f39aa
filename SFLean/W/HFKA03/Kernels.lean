module

public import SFLean.W.HFKA.Exhaustion
public import SFLean.Full.Contrib.HFKA03.GaussianPair

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.HFKA03

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.HFKA03

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem measurable_jointBridge (κ : ι → ℝ) (t : Defs.Paths.Duration) :
    Measurable (fun z : (Euclidean ι × Euclidean ι) × (ι → Defs.Paths.Noise) =>
      HFKA.euclideanBridgePath ι κ t z.1.1 z.1.2 z.2) := by
  let F (z : (Euclidean ι × Euclidean ι) × (ι → C(Defs.Paths.Time, ℝ))) :
      C(Defs.Paths.Time, Euclidean ι) :=
    ⟨fun s => WithLp.toLp 2 (fun i => z.1.1 i + s.val * (z.1.2 i - z.1.1 i) +
      Real.sqrt (2 * κ i * t.val) * z.2 i s), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ((Euclidean ι × Euclidean ι) ×
      (ι → C(Defs.Paths.Time, ℝ))) × Defs.Paths.Time =>
      WithLp.toLp 2 (fun i => z.1.1.1 i + z.2.val * (z.1.1.2 i - z.1.1.1 i) +
        Real.sqrt (2 * κ i * t.val) * z.1.2 i z.2))
    fun_prop
  exact hF.measurable.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
    Defs.Paths.measurable_bridge.comp ((measurable_pi_apply i).comp measurable_snd)))

omit [DecidableEq ι] in
theorem gaussianDensity_continuous (κ : ι → ℝ) (t : Defs.Paths.Duration) :
    Continuous (fun z : Euclidean ι × Euclidean ι => gaussianDensity ι κ t z.1 z.2) := by
  unfold gaussianDensity
  fun_prop

omit [DecidableEq ι] in
theorem zero_gaussian_nonneg (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    0 ≤ gaussianDensity ι (fun _ => 1) t x y := by
  have ht : 0 < t.val := t.property
  unfold gaussianDensity
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

theorem zeroKernel_measurable {G : Set (Euclidean ι)} (hG : IsOpen G)
    (t : Defs.Paths.Duration) :
    Measurable (fun z : Euclidean ι × Euclidean ι =>
      euclideanKernel ι (fun _ => 1) G (fun _ => 0) t z.1 z.2) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hW := (HFKA.measurable_pathWeight G hG (fun _ => 0) measurable_const 0
    (by simp) t).comp (measurable_jointBridge (fun _ => 1) t)
  have hI := (hW.stronglyMeasurable.integral_prod_right' (ν := bridgeNoiseLaw ι)).measurable
  exact Complex.measurable_ofReal.comp
    ((gaussianDensity_continuous (fun _ => 1) t).measurable.mul hI)

theorem zeroKernel_norm_le {G : Set (Euclidean ι)} (hG : IsOpen G)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    ‖euclideanKernel ι (fun _ => 1) G (fun _ => 0) t x y‖ ≤
      gaussianDensity ι (fun _ => 1) t x y := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have hp := HFKA.measurable_euclideanBridgePath ι (fun _ => 1) t x y
  have hle := HFKA.bridgeWeight_integral_le (bridgeNoiseLaw ι) G hG (fun _ => 0)
    measurable_const 0 (by simp) t _ hp
  simp only [zero_mul, Real.exp_zero] at hle
  have hnon : 0 ≤ ∫ ω, pathWeight G (fun _ => 0) t
      (bridgePoint ι (fun _ => 1) t x y ω) ∂bridgeNoiseLaw ι :=
    integral_nonneg fun _ => HFKA.pathWeight_nonneg _ _ _ _
  have hg := zero_gaussian_nonneg t x y
  change ‖((gaussianDensity ι (fun _ => 1) t x y *
    ∫ ω, pathWeight G (fun _ => 0) t (bridgePoint ι (fun _ => 1) t x y ω)
      ∂bridgeNoiseLaw ι : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg hnon)]
  simpa only [mul_one, HFKA.euclideanBridgePath, ContinuousMap.coe_mk] using
    mul_le_mul_of_nonneg_left hle hg

theorem kernelPair_norm_le_free {G : Set (Euclidean ι)} (hG : IsOpen G)
    (t : Defs.Paths.Duration) (f g : EuclideanL2 ι) (z : Euclidean ι × Euclidean ι) :
    ‖kernelPair (euclideanLaw ι) (euclideanKernel ι (fun _ => 1) G (fun _ => 0) t) f g z‖ ≤
      ‖kernelPair (euclideanLaw ι)
        (fun x y => (gaussianDensity ι (fun _ => 1) t x y : ℂ)) f g z‖ := by
  simp only [kernelPair, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_gaussian_nonneg t z.1 z.2)]
  gcongr
  exact zeroKernel_norm_le hG t z.1 z.2

theorem zeroKernelPair_tendsto (hpair : GaussianKernelPairStatement)
    {G : Set (Euclidean ι)} (hG : IsOpen G) (t : Defs.Paths.Duration)
    (f g : EuclideanL2 ι) :
    Tendsto (fun n => ∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) (innerDomain G n) (fun _ => 0) t) f g z
      ∂((euclideanLaw ι).prod (euclideanLaw ι))) atTop
      (𝓝 (∫ z, kernelPair (euclideanLaw ι)
        (euclideanKernel ι (fun _ => 1) G (fun _ => 0) t) f g z
        ∂((euclideanLaw ι).prod (euclideanLaw ι)))) := by
  let μ := (euclideanLaw ι).prod (euclideanLaw ι)
  let k := fun z : Euclidean ι × Euclidean ι =>
    (gaussianDensity ι (fun _ => 1) t z.1 z.2 : ℂ)
  have hk : Measurable k :=
    Complex.measurable_ofReal.comp (gaussianDensity_continuous (fun _ => 1) t).measurable
  have hkn : ∀ z, ‖k z‖ ≤ gaussianDensity ι (fun _ => 1) t z.1 z.2 := by
    intro z
    simp [k, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_gaussian_nonneg t z.1 z.2)]
  have hmajor := (hpair ι t k hk hkn).1 f g
  apply tendsto_integral_of_dominated_convergence
    (fun z => ‖kernelPair (euclideanLaw ι) (Function.curry k) f g z‖)
  · intro n
    exact ((hpair ι t _ (zeroKernel_measurable (HFKA.innerDomain_open G n) t)
      (fun z => zeroKernel_norm_le (HFKA.innerDomain_open G n) t z.1 z.2)).1 f g).1
  · exact hmajor.norm
  · intro n
    exact Eventually.of_forall (kernelPair_norm_le_free (HFKA.innerDomain_open G n) t f g)
  · apply Eventually.of_forall
    intro z
    exact (tendsto_const_nhds.mul
      (HFKA.euclideanKernel_inner_tendsto ι (fun _ => 1) (by simp) G hG (fun _ => 0)
        measurable_const 0 (by simp) t z.1 z.2)).mul tendsto_const_nhds

end SFLean.Full.W.HFKA03
