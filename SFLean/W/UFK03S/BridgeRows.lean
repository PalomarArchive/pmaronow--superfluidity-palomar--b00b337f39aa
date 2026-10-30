module

public import SFLean.W.UFK03S.GaussianEndpoint
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK03S

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem physical_integrable (G : Set (Euclidean ι)) (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (f : Operators.physicalSpace (euclideanFormDomain ι G)) :
    Integrable (f : EuclideanL2 ι) (euclideanLaw ι) := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := euclideanLaw_haar
  have hfin : (euclideanLaw ι) G ≠ ⊤ := hb.measure_lt_top.ne
  have hi := (integrable_indicator_iff hG.measurableSet).mpr
    (integrableOn_Lp_of_measure_ne_top (f : EuclideanL2 ι) (by norm_num) hfin)
  apply hi.congr
  filter_upwards [HFKA02.space_supported hG f] with x hx
  by_cases h : x ∈ G
  · simp [h]
  · simp [h, hx h]

theorem affineBridge_joint_continuous (t : Duration) (x : Euclidean ι) :
    Continuous (fun p : Euclidean ι × Coordinates ι => UFK04.affineBridgePath t x p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Euclidean ι × Coordinates ι) × Time =>
    WithLp.toLp 2 (fun i => x i + p.2.val * (p.1.1 i - x i) +
      Real.sqrt (2 * t.val) * p.1.2 i p.2))
  fun_prop

theorem bridgeCoordinates_end :
    ∀ᵐ b ∂UFK04.bridgeCoordinateLaw ι, ∀ i, b i oneTime = 0 := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : ι => OAI.HardSphere.Wiener.bridgeLaw) i).quasiMeasurePreserving.ae
    (OAI.HardSphere.bridge_endpoints.mono fun _ h => h.2)

theorem gaussianWeighted_integrable (t : Duration) (x : Euclidean ι)
    (f : EuclideanL2 ι) (hf : Integrable f (euclideanLaw ι)) :
    Integrable f ((euclideanLaw ι).withDensity
      (fun y => ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y))) := by
  let ρ := gaussianDensity ι (fun _ => 1) t x
  let C := ∏ i : ι, Real.rpow (4 * Real.pi * (1 : ℝ) * t.val) (-1 / 2 : ℝ)
  have hn (y : Euclidean ι) : 0 ≤ ρ y :=
    SFLean.Full.W.HFKA.gaussianDensity_nonneg ι (fun _ => 1) (fun _ => zero_lt_one) t x y
  have hρ : Measurable (fun y => Real.toNNReal (ρ y)) :=
    (gaussianDensity_continuous t x).measurable.real_toNNReal
  change Integrable f ((euclideanLaw ι).withDensity (fun y => (Real.toNNReal (ρ y) : ℝ≥0∞)))
  apply (integrable_withDensity_iff_integrable_smul hρ).mpr
  apply (hf.norm.const_mul C).mono' (hρ.aestronglyMeasurable.smul
    (Lp.memLp f).aestronglyMeasurable)
  filter_upwards [] with y
  change ‖Real.toNNReal (ρ y) • f y‖ ≤ C * ‖f y‖
  rw [NNReal.smul_def]
  change ‖((Real.toNNReal (ρ y) : ℝ) : ℂ) • f y‖ ≤ C * ‖f y‖
  rw [Real.coe_toNNReal _ (hn y), norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hn y)]
  exact mul_le_mul_of_nonneg_right
    (CCAL67.gaussianDensity_le_prefactor ι (fun _ => 1) (fun _ => zero_lt_one) t x y)
    (norm_nonneg _)

def pathEnd (G : Set (Euclidean ι)) (f : Euclidean ι → ℂ)
    (γ : C(Time, Euclidean ι)) : ℂ :=
  {γ | UFK04.pathStaysIn G γ}.indicator (fun γ => f (γ oneTime)) γ

theorem pathEnd_measurable (G : Set (Euclidean ι)) (hG : IsOpen G) (f : EuclideanL2 ι) :
    Measurable (pathEnd G f) :=
  (((Lp.stronglyMeasurable f).measurable.comp (ContinuousMap.measurable_eval oneTime)).indicator
    (UFK04.pathStaysIn_isOpen hG).measurableSet)

set_option maxHeartbeats 800000 in
theorem bridge_row_eq_motion (G : Set (Euclidean ι)) (hG : IsOpen G)
    (t : Duration) (x : Euclidean ι) (f : EuclideanL2 ι)
    (hf : Integrable f (euclideanLaw ι)) :
    (∫ w, pathEnd G f (motion t.val (x, w)) ∂coordinateLaw ι) =
      ∫ y, euclideanKernel ι (fun _ => 1) G (fun _ => 0) t x y * f y ∂euclideanLaw ι := by
  let μ := (euclideanLaw ι).withDensity
    (fun y => ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y))
  let ν := UFK04.bridgeCoordinateLaw ι
  let : IsProbabilityMeasure ν := by unfold ν UFK04.bridgeCoordinateLaw; infer_instance
  let : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← gaussianEndpoint_law]
    unfold gaussianCoordinates
    infer_instance
  let E : Set (Euclidean ι × Coordinates ι) :=
    {p | UFK04.pathStaysIn G (UFK04.affineBridgePath t x p.1 p.2)}
  have hE : MeasurableSet E :=
    (UFK04.pathStaysIn_isOpen hG).measurableSet.preimage (affineBridge_joint_continuous t x).measurable
  let F (p : Euclidean ι × Coordinates ι) : ℂ := E.indicator (fun p => f p.1) p
  have hF : Measurable F := ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).indicator hE
  have hi : Integrable F (μ.prod ν) := by
    apply (((gaussianWeighted_integrable t x f hf).norm).mul_prod
      (integrable_const (1 : ℝ) : Integrable (fun _ : Coordinates ι => (1 : ℝ)) ν)).mono'
        hF.aestronglyMeasurable
    filter_upwards [] with p
    simpa only [mul_one] using
      (norm_indicator_le_norm_self (s := E) (fun p : Euclidean ι × Coordinates ι => f p.1) p)
  have hAE : ∀ᵐ p ∂μ.prod ν, pathEnd G f (UFK04.affineBridgePath t x p.1 p.2) = F p := by
    have hends : ∀ᵐ p : Euclidean ι × Coordinates ι ∂μ.prod ν,
        ∀ i, p.2 i oneTime = 0 := by
      apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · exact Filter.Eventually.of_forall fun _ => bridgeCoordinates_end
      · simp only [setOf_forall]
        exact MeasurableSet.iInter fun i =>
          (isClosed_eq (by fun_prop : Continuous
            (fun p : Euclidean ι × Coordinates ι => p.2 i oneTime))
              (continuous_const (y := (0 : ℝ)))).measurableSet
    filter_upwards [hends] with p hp
    have he : UFK04.affineBridgePath t x p.1 p.2 oneTime = p.1 := by
      ext i
      change x i + 1 * (p.1 i - x i) + Real.sqrt (2 * t.val) * p.2 i oneTime = p.1 i
      rw [hp i]
      ring
    by_cases h : p ∈ E
    · have hh : UFK04.affineBridgePath t x p.1 p.2 ∈
          {γ | UFK04.pathStaysIn G γ} := h
      simp only [pathEnd, indicator_of_mem hh, F, indicator_of_mem h, he]
    · have hh : UFK04.affineBridgePath t x p.1 p.2 ∉
          {γ | UFK04.pathStaysIn G γ} := h
      simp only [pathEnd, indicator_of_notMem hh, F, indicator_of_notMem h]
  have hm : Measurable (fun w : Coordinates ι => motion t.val (x, w)) :=
    (motion_continuous t.val).measurable.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫ γ, pathEnd G f γ ∂((coordinateLaw ι).map (fun w => motion t.val (x, w))) :=
      (integral_map hm.aemeasurable (pathEnd_measurable G hG f).aestronglyMeasurable).symm
    _ = ∫ p, pathEnd G f (UFK04.affineBridgePath t x p.1 p.2) ∂μ.prod ν := by
      rw [motion_bridge_law, integral_map (affineBridge_joint_continuous t x).measurable.aemeasurable
        (pathEnd_measurable G hG f).aestronglyMeasurable]
    _ = ∫ p, F p ∂μ.prod ν := integral_congr_ae hAE
    _ = ∫ y, ∫ b, F (y, b) ∂ν ∂μ := integral_prod _ hi
    _ = ∫ y, UFK04.bridgeSurvivalMass G t x y • f y ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      change (∫ b, (UFK04.bridgeSurvivalEvent G t x y).indicator
        (fun _ => f y) b ∂ν) = _
      have hset : MeasurableSet (UFK04.bridgeSurvivalEvent G t x y) :=
        (UFK04.pathStaysIn_isOpen hG).measurableSet.preimage
          (UFK04.affineBridgePath_continuous t x y).measurable
      rw [integral_indicator_const (f y) hset]
      rfl
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (gaussianDensity_continuous t x).measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      have hn := SFLean.Full.W.HFKA.gaussianDensity_nonneg ι (fun _ => 1)
        (fun _ => zero_lt_one) t x y
      change (ENNReal.ofReal (gaussianDensity ι (fun _ => 1) t x y)).toReal •
        (UFK04.bridgeSurvivalMass G t x y • f y) =
          euclideanKernel ι (fun _ => 1) G (fun _ => 0) t x y * f y
      rw [ENNReal.toReal_ofReal hn, euclideanKernel, UFK04.bridgePathWeight_integral G hG]
      simp only [Complex.ofReal_mul, Complex.real_smul, smul_eq_mul]
      ring

end SFLean.Full.W.UFK03S
