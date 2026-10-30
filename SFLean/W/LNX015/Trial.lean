module

public import SFLean.Full.NCRI.BridgeNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import OAI.Analysis.HardSphere.Cutoffs.CubicMoment

@[expose] public section

/- Probability, endpoint, and regularity-moment facts for the frozen free trial. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.LNX015
open SFLean.Full.NCRI

lemma pin_endpoints (f : C(Time, ℝ)) : pin f 0 = 0 ∧ pin f 1 = 0 := by
  constructor <;> simp [pin, SFLean.Full.Defs.Paths.timeMap]

lemma trialPath_continuous (t : ℝ) (y z : R3) :
    Continuous (fun p : R3 × (Noise3 × Noise3) => trialPath t y z p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (R3 × (Noise3 × Noise3)) × Time =>
    (1-(leftTime p.2).val) • y + (leftTime p.2).val • p.1.1 +
    Real.sqrt (2*t) • WithLp.toLp 2 (fun c => pin (p.1.2.1 c) (leftTime p.2)) +
    ((1-(reverseTime (rightTime p.2)).val) • z + (reverseTime (rightTime p.2)).val • p.1.1 +
    Real.sqrt (2*t) • WithLp.toLp 2 (fun c => pin (p.1.2.2 c) (reverseTime (rightTime p.2)))) - p.1.1)
  unfold pin leftTime rightTime reverseTime
  fun_prop

lemma trialPath_endpoints (t : ℝ) (y z u : R3) (w : Noise3 × Noise3) :
    trialPath t y z u w 0 = y ∧
    trialPath t y z u w (clampTime (1/2)) = u ∧ trialPath t y z u w 1 = z := by
  constructor
  · ext c
    simp [trialPath, leg, leftTime, rightTime, reverseTime, pin, SFLean.Full.Defs.Paths.timeMap]
  · constructor <;> ext c <;>
      norm_num [trialPath, leg, leftTime, rightTime, reverseTime, pin, clampTime,
        SFLean.Full.Defs.Paths.timeMap]

def trialKernel (t : ℝ) (y z : R3) : ProbabilityTheory.Kernel R3 Path :=
  ((ProbabilityTheory.Kernel.deterministic id measurable_id).prod
    (ProbabilityTheory.Kernel.const R3 (noise3.prod noise3))).map
      (fun p => trialPath t y z p.1 p.2)

lemma noise3_probability : IsProbabilityMeasure noise3 := by
  let _ : IsProbabilityMeasure SFLean.Full.Defs.Paths.bridgeLaw := by
    rw [SFLean.Full.Defs.Paths.OAIBridge.bridge_correspondence.2]
    infer_instance
  unfold noise3
  infer_instance

lemma trialKernel_markov (t : ℝ) (y z : R3) :
    ProbabilityTheory.IsMarkovKernel (trialKernel t y z) := by
  let _ := noise3_probability
  unfold trialKernel
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _ (trialPath_continuous t y z).measurable

lemma trialKernel_apply (t : ℝ) (y z u : R3) : trialKernel t y z u = trial t y z u := by
  let _ := noise3_probability
  rw [trialKernel, ProbabilityTheory.Kernel.map_apply _ (trialPath_continuous t y z).measurable,
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.deterministic_apply,
    ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (trialPath_continuous t y z).measurable
      (measurable_const.prodMk measurable_id : Measurable (Prod.mk (id u)))]
  rfl

theorem free_trial : FreeTrialStatement := by
  intro t _ y z u
  let _ := noise3_probability
  refine ⟨by unfold trial; infer_instance, ?_, ?_⟩
  · have hevent : MeasurableSet {p : Path | p 0 = y ∧ p (clampTime (1/2)) = u ∧ p 1 = z} :=
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter
        ((measurableSet_eq_fun (ContinuousMap.measurable_eval (clampTime (1/2)))
          measurable_const).inter
        (measurableSet_eq_fun (ContinuousMap.measurable_eval 1) measurable_const))
    have hm : Measurable (trialPath t y z u) :=
      ((trialPath_continuous t y z).comp (continuous_const.prodMk continuous_id)).measurable
    apply (ae_map_iff hm.aemeasurable hevent).2
    exact ae_of_all _ (trialPath_endpoints t y z u)
  · simpa only [←trialKernel_apply] using (trialKernel t y z).measurable

lemma regularityMean_eq : regularityMean = OAI.HardSphere.PathCutoff.cubicMean := by
  have hm := SFLean.Full.Defs.Paths.OAIBridge.coordinate_wiener_correspondence 1
  unfold OAI.HardSphere.PathCutoff.cubicMean
  rw [←hm, integral_map]
  · rfl
  · exact (Measurable.of_eval fun d => SFLean.Full.Defs.Paths.measurable_wienerPath.comp
      (measurable_pi_apply d)).aemeasurable
  · exact OAI.HardSphere.PathCutoff.integrable_cubicNoise.aestronglyMeasurable.mono_ac
      (by rw [hm])

lemma regularityThreshold_eq : regularityThreshold =
    64 * (OAI.HardSphere.PathCutoff.meanCost + 1) := by
  rw [regularityThreshold, regularityMean_eq]
  rfl

theorem regularity_moment : RegularityMomentStatement := by
  have hmp : MeasurePreserving (SFLean.Full.Defs.Paths.OAIBridge.coordinatePaths 1)
      (SFLean.Full.Defs.Paths.independentNoise 1) (OAI.HardSphere.coordinateWiener 1) :=
    ⟨Measurable.of_eval fun d => SFLean.Full.Defs.Paths.measurable_wienerPath.comp
      (measurable_pi_apply d), SFLean.Full.Defs.Paths.OAIBridge.coordinate_wiener_correspondence 1⟩
  have hi := hmp.integrable_comp_of_integrable OAI.HardSphere.PathCutoff.integrable_cubicNoise
  constructor
  · exact hi
  · have hn : 0 ≤ regularityMean := integral_nonneg fun w => by
      have hw : 0 ≤ wienerSize w := Finset.sum_nonneg fun _ _ => norm_nonneg _
      positivity
    have he : 0 ≤ Real.exp 1 - 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    unfold regularityThreshold
    positivity

end SFLean.Full.W.LNX015
