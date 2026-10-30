module

public import SFLean.W.UFK25S.GaussianTaylor
public import SFLean.W.PATH018.Density
public import SFLean.W.HFKA03.Kernels

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Contrib.BHYP
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK25S

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem freeKernel_eq_density (t : Paths.Duration) (x y : Euclidean ι) :
    euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t x y =
      (gaussianDensity ι (fun _ => 1) t x y : ℂ) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Paths.noiseLaw
    infer_instance
  simp [euclideanKernel, pathWeight]

theorem density_eq_pdf (t : Paths.Duration) (x y : Euclidean ι) :
    gaussianDensity ι (fun _ => 1) t x y =
      ∏ i, gaussianPDFReal (x i) (Real.toNNReal (2 * t.val)) (y i) := by
  have ht := t.property
  simp only [gaussianDensity, gaussianPDFReal, Real.coe_toNNReal _ (by positivity : 0 ≤ 2*t.val),
    mul_one]
  apply Finset.prod_congr rfl
  intro i _
  have h1 : 2 * Real.pi * (2 * t.val) = 4 * Real.pi * t.val := by ring
  have h2 : 2 * (2 * t.val) = 4 * t.val := by ring
  rw [h1, h2, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  norm_num

theorem gaussian_affine_law (t : Paths.Duration) (x : Euclidean ι) :
    (stdGaussian (Euclidean ι)).map (fun z => x + Real.sqrt (2*t.val) • z) =
      (euclideanLaw ι).withDensity
        (fun y => ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y)) := by
  have ht := t.property
  let v := Real.toNNReal (2*t.val)
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have hreal (i : ι) : MeasurePreserving (fun z : ℝ => x i + Real.sqrt (2*t.val) * z)
      (gaussianReal 0 1) (gaussianReal (x i) v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun z : ℝ => x i + Real.sqrt (2*t.val) * z) =
      (fun z => x i + z) ∘ (fun z => Real.sqrt (2*t.val) * z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · apply NNReal.eq
      change (Real.sqrt (2*t.val))^2 * 1 = (v : ℝ)
      rw [mul_one, Real.sq_sqrt (by positivity : 0 ≤ 2*t.val)]
      exact (Real.coe_toNNReal _ (by positivity : 0 ≤ 2*t.val)).symm
  have hpi := measurePreserving_pi (fun _ : ι => gaussianReal 0 1)
    (fun i => gaussianReal (x i) v) hreal
  have hlaw : (stdGaussian (Euclidean ι)).map
      (fun z => x + Real.sqrt (2*t.val) • z) =
      (Measure.pi (fun i => gaussianReal (x i) v)).map (WithLp.toLp 2) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map
      (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop)),
      ← hpi.map_eq, Measure.map_map (by fun_prop) hpi.measurable]
    rfl
  rw [hlaw]
  have hd := PATH018.pi_density_real
    (fun _ : ι => (MeasureTheory.volume : Measure ℝ))
    (fun i => gaussianReal (x i) v)
    (fun i => gaussianPDFReal (x i) v)
    (fun i => integrable_gaussianPDFReal (x i) v)
    (fun i y => gaussianPDFReal_nonneg (x i) v y)
    (fun i => gaussianReal_of_var_ne_zero (x i) hv)
  rw [hd]
  have hp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → Euclidean ι)
      (Measure.pi (fun _ : ι => (MeasureTheory.volume : Measure ℝ))) (euclideanLaw ι) := by
    rw [euclideanLaw, (EuclideanSpace.basisFun ι ℝ).addHaar_eq_volume]
    exact PiLp.volume_preserving_toLp ι
  have hm : Measurable (fun y => ENNReal.ofReal
      (gaussianDensity ι (fun _ => 1) t x y)) :=
    ((HFKA03.gaussianDensity_continuous (fun _ => 1) t).comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  have hfun : (fun y : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal (x i) v (y i))) =
      (fun y => ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x (WithLp.toLp 2 y))) := by
    funext y
    exact congrArg ENNReal.ofReal (density_eq_pdf t x (WithLp.toLp 2 y)).symm
  rw [hfun]
  exact PATH018.map_density hp hm

theorem freeAverage_eq_kernelIntegral (t : Paths.Duration) (f : Euclidean ι → ℂ)
    (hf : Measurable f) (x : Euclidean ι) :
    freeAverage ι t.val f x =
      ∫ y, (gaussianDensity ι (fun _ => 1) t x y : ℂ) * f y ∂euclideanLaw ι := by
  have hm : Measurable (fun y => ENNReal.ofReal
      (gaussianDensity ι (fun _ => 1) t x y)) :=
    ((HFKA03.gaussianDensity_continuous (fun _ => 1) t).comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  rw [freeAverage, ← integral_map
    (Continuous.measurable (by fun_prop)).aemeasurable hf.aestronglyMeasurable,
    gaussian_affine_law t x,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (HFKA03.zero_gaussian_nonneg t x y), Complex.real_smul]

theorem free_density_bound (t : Paths.Duration) (x y : Euclidean ι) :
    gaussianDensity ι (fun _ => 1) t x y ≤
      ∏ _i : ι, Real.rpow (4 * Real.pi * t.val) (-1 / 2 : ℝ) := by
  have ht := t.property
  simp only [gaussianDensity, mul_one]
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  · intro i _
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

theorem free_pair_integrable (t : Paths.Duration) (f g : EuclideanL2 ι)
    (hf : Integrable (f : Euclidean ι → ℂ) (euclideanLaw ι))
    (hg : Integrable (g : Euclidean ι → ℂ) (euclideanLaw ι)) :
    Integrable (kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t) f g)
      ((euclideanLaw ι).prod (euclideanLaw ι)) := by
  let : SFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  let C := ∏ _i : ι, Real.rpow (4 * Real.pi * t.val) (-1 / 2 : ℝ)
  apply ((hg.norm.mul_prod hf.norm).const_mul C).mono'
  · apply Measurable.aestronglyMeasurable
    unfold kernelPair
    exact ((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
      (HFKA03.zeroKernel_measurable isOpen_univ t)).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  · filter_upwards [] with z
    simp only [kernelPair, freeKernel_eq_density, norm_mul, norm_star,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (HFKA03.zero_gaussian_nonneg t z.1 z.2)]
    calc
      ‖g z.1‖ * gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.2‖ ≤
          ‖g z.1‖ * C * ‖f z.2‖ := by
        gcongr
        exact free_density_bound t z.1 z.2
      _ = C * (‖g z.1‖ * ‖f z.2‖) := by ring

end SFLean.Full.W.UFK25S
