module

public import SFLean.W.UFK23.EndpointLaw
public import SFLean.W.FKW2.EndpointLaw
public import OAI.Analysis.HardSphere.Geometry.NormSqIntegral
public import Mathlib.Topology.CompactOpen

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK23

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open SFLean.Full.Contrib.UFK23

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem bridgeNoiseLaw_probability : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
  unfold bridgeNoiseLaw Defs.Paths.noiseLaw
  infer_instance

theorem euclideanLaw_sFinite : SFinite (euclideanLaw ι) := by
  unfold euclideanLaw
  infer_instance

theorem brownianEndpoint_measurable (t : ℝ) :
    Measurable (brownianEndpoint ι t) := by
  unfold brownianEndpoint
  have hn : Measurable (fun p : BrownianSample ι => endpointNoise ι p.2) :=
    (endpointNoise_measurable (ι := ι)).comp measurable_snd
  exact measurable_fst.add (hn.const_smul (Real.sqrt (2 * t)))

theorem brownianMotion_measurable (t : ℝ) :
    Measurable (brownianMotion ι t) := by
  let components (p : BrownianSample ι) : ι → C(Defs.Paths.Time, ℝ) :=
    fun i => Defs.Paths.wienerPath (p.2 i)
  have hcomponents : Measurable components := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun p : BrownianSample ι =>
      Defs.Paths.wienerPath (p.2 i))
    exact Defs.Paths.measurable_wienerPath.comp
      ((measurable_pi_apply i).comp measurable_snd)
  let pack (b : ι → C(Defs.Paths.Time, ℝ)) :
      C(Defs.Paths.Time, Euclidean ι) :=
    ⟨fun s => WithLp.toLp 2 (fun i => b i s), by fun_prop⟩
  have hpack : Continuous pack := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (ι → C(Defs.Paths.Time, ℝ)) × Defs.Paths.Time =>
      WithLp.toLp 2 (fun i => p.1 i p.2))
    fun_prop
  let motion (q : Euclidean ι × C(Defs.Paths.Time, Euclidean ι)) :=
    ContinuousMap.const Defs.Paths.Time q.1 + Real.sqrt (2 * t) • q.2
  have hmotion : Continuous motion := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p :
      (Euclidean ι × C(Defs.Paths.Time, Euclidean ι)) × Defs.Paths.Time =>
        p.1.1 + Real.sqrt (2 * t) • p.1.2 p.2)
    fun_prop
  have hinput : Measurable (fun p : BrownianSample ι =>
      (p.1, pack (components p))) :=
    measurable_fst.prodMk (hpack.measurable.comp hcomponents)
  have heq : brownianMotion ι t = fun p => motion (p.1, pack (components p)) := by
    funext p
    ext s
    rfl
  rw [heq]
  exact hmotion.measurable.comp hinput

theorem brownianSurvival_measurable (G : Set (Euclidean ι)) (hG : IsOpen G)
    (t : ℝ) : MeasurableSet (brownianSurvival ι G t) := by
  have hOpen : IsOpen {f : C(Defs.Paths.Time, Euclidean ι) | Set.range f ⊆ G} :=
    ContinuousMap.isOpen_setOfPred_range_subset hG
  have hEq : brownianSurvival ι G t = brownianMotion ι t ⁻¹'
      {f : C(Defs.Paths.Time, Euclidean ι) | Set.range f ⊆ G} := by
    ext p
    simp [brownianSurvival, Set.range_subset_iff]
  rw [hEq]
  exact hOpen.measurableSet.preimage (brownianMotion_measurable (ι := ι) t)

theorem brownianEndpoint_preserving (t : ℝ) :
    MeasurePreserving (brownianEndpoint ι t) (brownianSampleLaw ι) (euclideanLaw ι) := by
  let μ := euclideanLaw ι
  let ν := bridgeNoiseLaw ι
  let shift (ω : ι → Defs.Paths.Noise) := Real.sqrt (2 * t) • endpointNoise ι ω
  letI : SFinite μ := euclideanLaw_sFinite (ι := ι)
  letI : IsProbabilityMeasure ν := bridgeNoiseLaw_probability (ι := ι)
  letI : SFinite ν := by infer_instance
  let : Measure.IsAddHaarMeasure μ := by unfold μ euclideanLaw; infer_instance
  have hshift : Measurable shift := by
    unfold shift
    exact (endpointNoise_measurable (ι := ι)).const_smul (Real.sqrt (2 * t))
  have hs := (MeasurePreserving.id ν).skew_product
    (show Measurable (Function.uncurry
      (fun ω : ι → Defs.Paths.Noise => fun x : Euclidean ι => x + shift ω)) from by
        change Measurable (fun p : (ι → Defs.Paths.Noise) × Euclidean ι =>
          p.2 + shift p.1)
        exact measurable_snd.add (hshift.comp measurable_fst))
    (Eventually.of_forall fun ω =>
      (measurePreserving_add_right μ (shift ω)).map_eq)
  change MeasurePreserving (fun p : Euclidean ι × (ι → Defs.Paths.Noise) =>
    p.1 + shift p.2) (μ.prod ν) μ
  exact measurePreserving_snd.comp (hs.comp (Measure.measurePreserving_swap))

theorem endpointNoise_preserving :
    MeasurePreserving (endpointNoise ι) (bridgeNoiseLaw ι)
      (stdGaussian (Euclidean ι)) :=
  ⟨endpointNoise_measurable (ι := ι), endpointNoise_law (ι := ι)⟩

def pullStart : EuclideanL2 ι →ₗᵢ[ℂ] Lp ℂ 2 (brownianSampleLaw ι) := by
  letI : SFinite (euclideanLaw ι) := euclideanLaw_sFinite (ι := ι)
  letI : IsProbabilityMeasure (bridgeNoiseLaw ι) := bridgeNoiseLaw_probability (ι := ι)
  letI : SFinite (bridgeNoiseLaw ι) := by infer_instance
  exact Lp.compMeasurePreservingₗᵢ ℂ Prod.fst measurePreserving_fst

def pullEnd (t : ℝ) : EuclideanL2 ι →ₗᵢ[ℂ] Lp ℂ 2 (brownianSampleLaw ι) := by
  letI : SFinite (euclideanLaw ι) := euclideanLaw_sFinite (ι := ι)
  letI : IsProbabilityMeasure (bridgeNoiseLaw ι) := bridgeNoiseLaw_probability (ι := ι)
  letI : SFinite (bridgeNoiseLaw ι) := by infer_instance
  exact Lp.compMeasurePreservingₗᵢ ℂ (brownianEndpoint ι t)
    (brownianEndpoint_preserving (ι := ι) t)

theorem pullStart_ae (g : EuclideanL2 ι) :
    pullStart (ι := ι) g =ᵐ[brownianSampleLaw ι] fun p => g p.1 :=
  by
    letI : SFinite (euclideanLaw ι) := euclideanLaw_sFinite (ι := ι)
    letI : IsProbabilityMeasure (bridgeNoiseLaw ι) := bridgeNoiseLaw_probability (ι := ι)
    letI : SFinite (bridgeNoiseLaw ι) := by infer_instance
    exact Lp.coeFn_compMeasurePreserving g measurePreserving_fst

theorem pullEnd_ae (t : ℝ) (g : EuclideanL2 ι) :
    pullEnd (ι := ι) t g =ᵐ[brownianSampleLaw ι]
      fun p => g (brownianEndpoint ι t p) :=
  by
    letI : SFinite (euclideanLaw ι) := euclideanLaw_sFinite (ι := ι)
    letI : IsProbabilityMeasure (bridgeNoiseLaw ι) := bridgeNoiseLaw_probability (ι := ι)
    letI : SFinite (bridgeNoiseLaw ι) := by infer_instance
    exact Lp.coeFn_compMeasurePreserving g (brownianEndpoint_preserving (ι := ι) t)

theorem freeIncrementEnergy_eq_pathNorm (t : ℝ) (g : EuclideanL2 ι) :
    freeIncrementEnergy ι t g =
      ENNReal.ofReal (‖pullStart (ι := ι) g - pullEnd (ι := ι) t g‖ ^ 2) := by
  let μ := euclideanLaw ι
  let ν := bridgeNoiseLaw ι
  let S := brownianSampleLaw ι
  letI : SFinite μ := euclideanLaw_sFinite (ι := ι)
  letI : IsProbabilityMeasure ν := bridgeNoiseLaw_probability (ι := ι)
  letI : SFinite ν := by infer_instance
  letI : SFinite S := by unfold S brownianSampleLaw; infer_instance
  let d (z : Euclidean ι) := Real.sqrt (2 * t) • z
  let F (p : Euclidean ι × Euclidean ι) : ℝ≥0∞ :=
    ENNReal.ofReal (‖g (p.1 + d p.2) - g p.1‖ ^ 2)
  let J (p : BrownianSample ι) : ℝ≥0∞ :=
    ENNReal.ofReal (‖g (brownianEndpoint ι t p) - g p.1‖ ^ 2)
  have hF : Measurable F := by
    dsimp [F, d]
    have hplus : Continuous (fun p : Euclidean ι × Euclidean ι =>
        p.1 + Real.sqrt (2 * t) • p.2) := by fun_prop
    exact (((Lp.stronglyMeasurable g).measurable.comp hplus.measurable).sub
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).norm.pow_const 2
      |>.ennreal_ofReal
  have hp : MeasurePreserving
      (fun p : BrownianSample ι => (p.1, endpointNoise ι p.2))
      S (μ.prod (stdGaussian (Euclidean ι))) := by
    exact (MeasurePreserving.id μ).prod
      (endpointNoise_preserving (ι := ι))
  have hlin : freeIncrementEnergy ι t g =
      ∫⁻ p : Euclidean ι × Euclidean ι, F p ∂(μ.prod (stdGaussian (Euclidean ι))) := by
    unfold freeIncrementEnergy
    rw [lintegral_prod _ hF.aemeasurable]
  have hchange :
      (∫⁻ p : Euclidean ι × Euclidean ι, F p ∂(μ.prod (stdGaussian (Euclidean ι)))) =
      ∫⁻ p : BrownianSample ι, J p ∂S := by
    simpa only [F, J, d, brownianEndpoint, endpointNoise] using
      (hp.lintegral_comp hF).symm
  have hdiff : pullStart (ι := ι) g - pullEnd (ι := ι) t g =ᵐ[S]
      fun p => g p.1 - g (brownianEndpoint ι t p) := by
    filter_upwards [Lp.coeFn_sub (pullStart (ι := ι) g) (pullEnd (ι := ι) t g),
      pullStart_ae (ι := ι) g, pullEnd_ae (ι := ι) t g] with p hsub h0 h1
    rw [hsub, Pi.sub_apply, h0, h1]
  rw [hlin, hchange, OAI.IndicatorStrong.norm_sq_integral,
    ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp (pullStart (ι := ι) g - pullEnd (ι := ι) t g)).integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun p => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [hdiff] with p hp
  rw [hp, norm_sub_rev]

end SFLean.Full.W.UFK23
