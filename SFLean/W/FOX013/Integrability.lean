module

public import SFLean.Full.Operators.Fix.PhaseSplits
public import SFLean.W.SLW004.Torus
public import SFLean.W.PATH005.Kernel
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH006.AreaGeometry
public import SFLean.W.PATH013.Domains
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX013
open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Operators.Fix

theorem measurable_firstWinding (N : ℕ) (L : Length) : Measurable (firstWinding N L) :=
  (measurable_pi_apply 0).comp
    ((WithLp.measurable_ofLp 2 _).comp (SLW004.measurable_winding N L))

theorem measurable_twist (N : ℕ) (L : Length) (θ : ℝ) :
    Measurable (fun s => twistPhase (firstWinding N L s) θ) := by
  unfold twistPhase
  exact Complex.continuous_exp.measurable.comp
    (((measurable_firstWinding N L).const_mul θ).complex_ofReal.const_mul Complex.I)

theorem twist_norm (w θ : ℝ) : ‖twistPhase w θ‖ = 1 := by
  simp [twistPhase, Complex.norm_exp]

theorem finite_euclideanBridge (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N) :
    IsFiniteMeasure (Paths.euclideanBridge N β X Y) := by
  let := PATH005.normalized_bridge_probability N β X Y
  exact (Paths.normalizedEuclideanBridge N β X Y).smul_finite
    (PATH005.endpoint_weight_ne_top N β X Y)

theorem finite_torusBridge (N : ℕ) (L : Length) (β : Paths.Duration)
    (X Y : Paths.Start N) : IsFiniteMeasure (Paths.torusBridge N L β X Y) := by
  obtain ⟨C, hC, hbound⟩ := SLW004.lattice_endpoint_bound N L β
  constructor
  apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr hC)
  change Measure.sum _ univ ≤ C
  rw [Measure.sum_apply _ MeasurableSet.univ]
  apply le_trans _ (hbound X Y)
  apply ENNReal.tsum_le_tsum
  intro k
  rw [Measure.map_apply_of_aemeasurable
    (PATH013.measurable_projectedPath N L).aemeasurable MeasurableSet.univ]
  simp only [preimage_univ, PATH005.euclidean_bridge_univ]
  exact le_rfl

theorem TorusPhaseKernelIntegrabilityStatementV2_holds :
    SFLean.Full.Operators.Fix.TorusPhaseKernelIntegrabilityStatementV2 := by
  intro N _ L a T _ _ θ X Y σ
  let := finite_torusBridge N L (duration T) (Paths.representative N L X)
    (Paths.representative N L (fun i => Y (σ i)))
  change Integrable _ ((Paths.torusBridge N L (duration T) (Paths.representative N L X)
    (Paths.representative N L (fun i => Y (σ i)))).restrict (Paths.survives N L a))
  apply Integrable.mono' (integrable_const (1 : ℝ))
  · exact ((measurable_twist N L θ).comp measurable_prodMk_left).aestronglyMeasurable
  · exact ae_of_all _ fun x => (twist_norm _ _).le

theorem finite_timeLaw : IsFiniteMeasure timeLaw := by
  let : IsFiniteMeasureOnCompacts realLebesgue := by
    unfold realLebesgue
    infer_instance
  let : IsFiniteMeasure (realLebesgue.restrict (Icc 0 1)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  exact Measure.isFiniteMeasure_map _ _

theorem continuous_radiusIntegrand (N : ℕ) (n center : R3) :
    Continuous (fun p : Paths.ContainerSample N × Paths.Time =>
      radiusIntegrand N n center p.1 p.2) := by
  unfold radiusIntegrand cross3
  fun_prop

theorem integrable_radiusIntegrand (N : ℕ) (n center : R3)
    (s : Paths.ContainerSample N) : Integrable (radiusIntegrand N n center s) timeLaw := by
  let := finite_timeLaw
  exact ((continuous_radiusIntegrand N n center).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem measurable_radiusTime (N : ℕ) (T : Temperature) (n center : R3) :
    Measurable (radiusTime N T n center) := by
  let := finite_timeLaw
  have hf := (continuous_radiusIntegrand N n center).measurable.stronglyMeasurable
  exact (hf.integral_prod_right' (ν := timeLaw)).measurable.const_mul _

theorem measurable_projectedArea (N : ℕ) (n center : R3) :
    Measurable (projectedArea N n center) := by
  exact measurable_const.inner
    (PATH006.measurable_area PATH007.AreaBorelStatement_holds N center)

theorem measurable_rotation (N : ℕ) (T : Temperature) (n center : R3) (ω : ℝ) :
    Measurable (fun s => rotationPhase (projectedArea N n center s)
      (radiusTime N T n center s) ω) := by
  unfold rotationPhase
  exact Complex.continuous_exp.measurable.comp
    ((((measurable_projectedArea N n center).const_mul ω).complex_ofReal.const_mul
      (-Complex.I)).add
      (((measurable_radiusTime N T n center).const_mul (ω ^ 2 / 4)).complex_ofReal))

theorem rotation_norm (a b ω : ℝ) :
    ‖rotationPhase a b ω‖ = Real.exp (ω ^ 2 / 4 * b) := by
  rw [rotationPhase, Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem radiusTime_bound (N : ℕ) (U : Set R3) (T : Temperature) (n center : R3)
    (hb : Bornology.IsBounded U) :
    ∃ C : ℝ, ∀ s : Paths.ContainerSample N,
      s.2 ∈ Paths.containerSurvives N unitLength 0 U → radiusTime N T n center s ≤ C := by
  have hc : Continuous (fun x : R3 => ‖cross3 n (x - center)‖ ^ 2) := by
    unfold cross3
    fun_prop
  obtain ⟨B, hB⟩ := (hb.isCompact_closure.image hc).isBounded.exists_norm_le
  let := finite_timeLaw
  refine ⟨T.val⁻¹ * (timeLaw.real univ * ((N : ℝ) * B)), ?_⟩
  intro s hs
  unfold radiusTime
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr T.property.le)
  calc
    _ ≤ ∫ _t, (N : ℝ) * B ∂timeLaw := by
      apply integral_mono (integrable_radiusIntegrand N n center s) (integrable_const _)
      intro t
      calc
        radiusIntegrand N n center s t ≤ ∑ _i : Fin N, B := by
          apply Finset.sum_le_sum
          intro i _
          have hi := (hs t).1 i
          have hU : s.2 t i ∈ U := by
            simpa [Paths.dilatedContainer, unitLength] using hi
          exact (le_abs_self _).trans
            (hB _ (mem_image_of_mem _ (subset_closure hU)))
        _ = _ := by simp
    _ = _ := by rw [integral_const, smul_eq_mul]

theorem ContainerPhaseKernelIntegrabilityStatementV2_holds :
    SFLean.Full.Operators.Fix.ContainerPhaseKernelIntegrabilityStatementV2 := by
  intro N _ U a T hopen hb ha _ n center _ ω X Y σ
  let := finite_euclideanBridge N (duration T) (configurationStart X)
    (fun i => configurationStart Y (σ i))
  change Integrable _ ((Paths.euclideanBridge N (duration T) (configurationStart X)
    (fun i => configurationStart Y (σ i))).restrict (Paths.containerSurvives N unitLength a U))
  obtain ⟨C, hC⟩ := radiusTime_bound N U T n center hb
  apply Integrable.mono' (integrable_const (Real.exp (ω ^ 2 / 4 * C)))
  · exact ((measurable_rotation N T n center ω).comp
      measurable_prodMk_left).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem
      (PATH013.DomainMeasurableStatement_holds.2 N unitLength a U hopen).2.measurableSet]
      with x hx
    rw [containerPhaseIntegrand, rotation_norm]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hC
    intro t
    exact ⟨(hx t).1, fun i j hij => lt_trans (by positivity) ((hx t).2 i j hij)⟩

end SFLean.Full.W.FOX013
