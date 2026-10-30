module

public import SFLean.W.UFK28O.PeriodicSmooth
public import SFLean.W.UFK07S.Tiling
public import SFLean.W.UFK21S.FreePeriodic

@[expose] public section

/-! The literal free periodic kernel acting on a smooth periodic function is the anisotropic
Gaussian average of its lift, started at the cell representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK28O

open Operators Contrib.BHYP Contrib.HFKA UFK07S UFK21S

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

theorem freeKernel_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (x y : Periodic ι L) :
    periodicKernel ι L κ univ (fun _ => 0) t x y = (freePeriodicDensity ι L κ t (x, y) : ℂ) := by
  have : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  rw [HFKA06.periodicKernel_zero_eq ι L κ hκ univ isOpen_univ t]
  simp only [freePeriodicDensity, freePeriodicMass, freeLatticeMass, periodicMass]
  congr 3
  funext k
  simp [pathWeight]

theorem coverDensity_eq (κ : ι → ℝ) (t : Defs.Paths.Duration) (x y : ι → ℝ) :
    coverDensity κ t x y = gaussianDensity ι κ t (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  unfold coverDensity scalarDensity gaussianDensity
  rfl

theorem coverDensity_lintegral (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (x : ι → ℝ) :
    (∫⁻ z, ENNReal.ofReal (coverDensity κ t x z) ∂coverLaw ι) = 1 := by
  have h := congrArg (fun μ : Measure (ι → ℝ) => μ univ) (coverGaussian_density κ hκ t x)
  simp only [measure_univ] at h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

theorem measurable_coverDensity (κ : ι → ℝ) (t : Defs.Paths.Duration) (x : ι → ℝ) :
    Measurable (coverDensity κ t x) := by
  unfold coverDensity scalarDensity
  fun_prop

theorem coverDensity_integrable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (x : ι → ℝ) : Integrable (coverDensity κ t x) (coverLaw ι) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (measurable_coverDensity ι κ t x).ennreal_ofReal.aemeasurable
    (by rw [coverDensity_lintegral ι κ hκ t x]; exact ENNReal.one_ne_top)
  refine h.congr (Eventually.of_forall fun z => ?_)
  exact ENNReal.toReal_ofReal (coverDensity_nonneg κ hκ t x z)

theorem measurable_periodicProject : Measurable (periodicProject ι L) :=
  Measurable.of_eval fun i =>
    (AddCircle.continuous_mk' L.val).measurable.comp (measurable_pi_apply i)

/-- Unfolding the lattice sum of the free kernel against a periodic function. -/
theorem free_unfold (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    {f : Periodic ι L → ℂ} (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (x : Periodic ι L) :
    (∫ y, (freePeriodicDensity ι L κ t (x, y) : ℂ) * f y ∂periodicLaw ι L) =
      ∫ z, (coverDensity κ t (periodicRepresentative ι L x) z : ℂ) *
        f (periodicProject ι L z) ∂coverLaw ι := by
  set X := periodicRepresentative ι L x
  set p : (ι → ℝ) → ℝ := coverDensity κ t X with hp_def
  set F : (ι → ℝ) → ℂ := fun z => f (periodicProject ι L z) with hF_def
  obtain ⟨B, hB⟩ := lift_bound ι L hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hp0 (z : ι → ℝ) : 0 ≤ p z := coverDensity_nonneg κ hκ t X z
  have hpm : Measurable p := measurable_coverDensity ι κ t X
  have hFc : Continuous F := hf.continuous
  have hlift (k : ι → ℤ) : Measurable (fun w : ι → ℝ => liftEndpoint ι L w k) := by
    unfold liftEndpoint
    fun_prop
  have hgm : Measurable (fun z => (p z : ℂ) * F z) :=
    (Complex.measurable_ofReal.comp hpm).mul hFc.measurable
  have hint : Integrable (fun z => (p z : ℂ) * F z) (coverLaw ι) := by
    refine ((coverDensity_integrable ι κ hκ t X).mul_const B).mono'
      hgm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp0 z)]
    exact mul_le_mul_of_nonneg_left (hB z) (hp0 z)
  have hmap (k : ι → ℤ) :
      (∫ z, (p z : ℂ) * F z ∂(cellLaw ι L).map (fun w => liftEndpoint ι L w k)) =
        ∫ w, (p (liftEndpoint ι L w k) : ℂ) * F w ∂cellLaw ι L := by
    rw [integral_map (hlift k).aemeasurable hgm.aestronglyMeasurable]
    congr 1
    funext w
    simp only [hF_def, project_lift]
  have hrhs : (∫ z, (p z : ℂ) * F z ∂coverLaw ι) =
      ∑' k : ι → ℤ, ∫ w, (p (liftEndpoint ι L w k) : ℂ) * F w ∂cellLaw ι L := by
    rw [← coverLaw_tiling ι L] at hint ⊢
    rw [integral_sum_measure hint]
    exact tsum_congr hmap
  have hsum : (∑' k : ι → ℤ, ∫⁻ w, ‖(p (liftEndpoint ι L w k) : ℂ) * F w‖ₑ ∂cellLaw ι L) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal B * 1) (by simp)
    rw [← coverDensity_lintegral ι κ hκ t X, lintegral_cover_tiling ι L _ hpm.ennreal_ofReal,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hp0 _), ← ENNReal.ofReal_mul hB0, mul_comm B]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hB w) (hp0 _))
  have htsum := integral_tsum (μ := cellLaw ι L)
    (f := fun (k : ι → ℤ) (w : ι → ℝ) => (p (liftEndpoint ι L w k) : ℂ) * F w)
    (fun k => ((Complex.measurable_ofReal.comp (hpm.comp (hlift k))).mul
      hFc.measurable).aestronglyMeasurable) hsum
  rw [hrhs, ← htsum]
  have hym : Measurable (fun y => (freePeriodicDensity ι L κ t (x, y) : ℂ) * f y) :=
    (Complex.measurable_ofReal.comp ((measurable_freePeriodicDensity ι L κ hκ t).comp
      (measurable_const.prodMk measurable_id))).mul
        (UFK28S.periodic_smooth_continuous ι L hf).measurable
  rw [← cellLaw_project ι L, integral_map (measurable_periodicProject ι L).aemeasurable
    (by rw [cellLaw_project ι L]; exact hym.aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [cellLaw_ae_mem ι L] with w hw
  rw [tsum_mul_right, ← Complex.ofReal_tsum]
  congr 2
  simp only [freePeriodicDensity, freePeriodicMass, freeLatticeMass,
    representative_project ι L hw]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  congr 1
  funext k
  rw [ENNReal.toReal_ofReal (HFKA.gaussianDensity_nonneg ι κ hκ t _ _), hp_def,
    coverDensity_eq]
  rfl

/-- The diagonal square-root scaling of the named standard Gaussian. -/
def diagScale (κ : ι → ℝ) : Euclidean ι →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => Real.sqrt (κ i) • EuclideanSpace.proj i

theorem diagScale_apply (κ : ι → ℝ) (W : Euclidean ι) (i : ι) :
    diagScale ι κ W i = Real.sqrt (κ i) * W i := by
  simp [diagScale]

theorem cover_gaussian (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (X : ι → ℝ) {F : (ι → ℝ) → ℂ} (hF : Continuous F) :
    (∫ z, (coverDensity κ t X z : ℂ) * F z ∂coverLaw ι) =
      gaussAverage (diagScale ι κ) F X t.val := by
  have ht := t.property
  have hpm : Measurable (fun z => ENNReal.ofReal (coverDensity κ t X z)) :=
    (measurable_coverDensity ι κ t X).ennreal_ofReal
  have he : (fun z => (coverDensity κ t X z : ℂ) * F z) =
      fun z => (ENNReal.ofReal (coverDensity κ t X z)).toReal • F z := by
    funext z
    rw [ENNReal.toReal_ofReal (coverDensity_nonneg κ hκ t X z), Complex.real_smul]
  rw [he, ← integral_withDensity_eq_integral_toReal_smul hpm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← coverGaussian_density κ hκ t X]
  have hreal (i : ι) : MeasurePreserving
      (fun z : ℝ => X i + Real.sqrt (2 * t.val) * (Real.sqrt (κ i) * z))
      (gaussianReal 0 1) (gaussianReal (X i) (Real.toNNReal (2 * κ i * t.val))) := by
    have hk := hκ i
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun z : ℝ => X i + Real.sqrt (2 * t.val) * (Real.sqrt (κ i) * z)) =
      (fun z => X i + z) ∘ (fun z => (Real.sqrt (2 * t.val) * Real.sqrt (κ i)) * z) from by
        funext z; simp only [Function.comp_apply]; ring,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · apply NNReal.eq
      change (Real.sqrt (2 * t.val) * Real.sqrt (κ i))^2 * 1 =
        ((Real.toNNReal (2 * κ i * t.val) : NNReal) : ℝ)
      rw [mul_one, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk.le,
        Real.coe_toNNReal _ (by positivity)]
      ring
  have hpi := measurePreserving_pi (fun _ : ι => gaussianReal 0 1)
    (fun i => gaussianReal (X i) (Real.toNNReal (2 * κ i * t.val))) hreal
  rw [← hpi.map_eq, integral_map hpi.measurable.aemeasurable hF.aestronglyMeasurable]
  unfold gaussAverage
  have hc : Continuous (fun Z : Euclidean ι => F (X + Real.sqrt (2 * t.val) • diagScale ι κ Z)) :=
    hF.comp (by fun_prop)
  rw [← map_pi_eq_stdGaussian, integral_map (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable
    hc.aestronglyMeasurable]
  congr 1

/-- The free kernel action on a smooth periodic function is the Gaussian average of its
lift at the cell representative. -/
theorem freeAction_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    {f : Periodic ι L → ℂ} (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
    (x : Periodic ι L) :
    (∫ y, periodicKernel ι L κ univ (fun _ => 0) t x y * f y ∂periodicLaw ι L) =
      gaussAverage (diagScale ι κ) (fun z => f (periodicProject ι L z))
        (periodicRepresentative ι L x) t.val := by
  simp_rw [freeKernel_eq ι L κ hκ t x]
  rw [free_unfold ι L κ hκ t hf x]
  exact cover_gaussian ι κ hκ t _ hf.continuous

end SFLean.Full.W.UFK28O
