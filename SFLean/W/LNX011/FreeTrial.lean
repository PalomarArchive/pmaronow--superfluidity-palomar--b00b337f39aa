module

public import SFLean.Full.NCRI.BridgeNodes
public import SFLean.W.PATH005.Kernel

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX011
open SFLean.Full.NCRI

theorem scalarBridge_probability :
    IsProbabilityMeasure SFLean.Full.Defs.Paths.bridgeLaw := by
  let : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  unfold SFLean.Full.Defs.Paths.bridgeLaw
  infer_instance

theorem noise3_probability : IsProbabilityMeasure noise3 := by
  let := scalarBridge_probability
  unfold noise3
  infer_instance

theorem continuous_trialPath (t : ℝ) (y z : R3) :
    Continuous (fun p : R3 × (Noise3 × Noise3) => trialPath t y z p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (R3 × (Noise3 × Noise3)) × Time =>
    leg t y p.1.1 p.1.2.1 (leftTime p.2) +
      leg t z p.1.1 p.1.2.2 (reverseTime (rightTime p.2)) - p.1.1)
  unfold leg pin
  simp only [ContinuousMap.coe_mk, ContinuousMap.sub_apply, ContinuousMap.smul_apply]
  unfold leftTime rightTime reverseTime
  fun_prop

theorem measurable_trial (t : ℝ) (y z : R3) :
    Measurable (fun u : R3 => trial t y z u) := by
  let := noise3_probability
  exact SFLean.Full.W.PATH005.measurable_parameter_map (noise3.prod noise3) _
    (continuous_trialPath t y z).measurable

@[simp] theorem pin_zero (f : C(Time, ℝ)) : pin f 0 = 0 := by
  simp [pin, SFLean.Full.Defs.Paths.timeMap]

@[simp] theorem pin_one (f : C(Time, ℝ)) : pin f 1 = 0 := by
  simp [pin, SFLean.Full.Defs.Paths.timeMap]

@[simp] theorem leg_zero (t : ℝ) (y z : R3) (w : Noise3) : leg t y z w 0 = y := by
  ext c
  simp [leg]

@[simp] theorem leg_one (t : ℝ) (y z : R3) (w : Noise3) : leg t y z w 1 = z := by
  ext c
  simp [leg]

theorem trialPath_endpoints (t : ℝ) (y z u : R3) (w : Noise3 × Noise3) :
    trialPath t y z u w 0 = y ∧
      trialPath t y z u w (clampTime (1/2)) = u ∧ trialPath t y z u w 1 = z := by
  have hl0 : leftTime 0 = 0 := by ext; norm_num [leftTime]
  have hr0 : reverseTime (rightTime 0) = 1 := by ext; norm_num [reverseTime, rightTime]
  have hl1 : leftTime 1 = 1 := by ext; norm_num [leftTime]
  have hr1 : reverseTime (rightTime 1) = 0 := by ext; norm_num [reverseTime, rightTime]
  have hlm : leftTime (clampTime (1/2)) = 1 := by ext; norm_num [leftTime, clampTime]
  have hrm : reverseTime (rightTime (clampTime (1/2))) = 1 := by
    ext; norm_num [reverseTime, rightTime, clampTime]
  simp only [trialPath, ContinuousMap.coe_mk, hl0, hr0, hl1, hr1, hlm, hrm,
    leg_zero, leg_one]
  exact ⟨add_sub_cancel_right _ _, add_sub_cancel_right _ _, add_sub_cancel_left _ _⟩

theorem FreeTrialStatement_holds : SFLean.Full.NCRI.FreeTrialStatement := by
  intro t _ht y z u
  let := noise3_probability
  have hm : Measurable (trialPath t y z u) :=
    ((continuous_trialPath t y z).comp
      (continuous_const.prodMk
        (continuous_id : Continuous (id : Noise3 × Noise3 → Noise3 × Noise3)))).measurable
  have hp : IsProbabilityMeasure (trial t y z u) := by
    unfold trial
    infer_instance
  refine ⟨hp, ?_, measurable_trial t y z⟩
  have hset : MeasurableSet {w : Path |
      w 0 = y ∧ w (clampTime (1/2)) = u ∧ w 1 = z} :=
    MeasurableSet.inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)
      ((measurableSet_eq_fun (ContinuousMap.measurable_eval (clampTime (1/2)))
        measurable_const).inter
        (measurableSet_eq_fun (ContinuousMap.measurable_eval 1) measurable_const))
  exact (ae_map_iff hm.aemeasurable hset).mpr
    (Eventually.of_forall (trialPath_endpoints t y z u))

end SFLean.Full.W.LNX011
