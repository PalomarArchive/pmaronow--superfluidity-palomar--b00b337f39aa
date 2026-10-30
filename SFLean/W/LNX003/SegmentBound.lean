module

public import SFLean.W.LNX003.Container
public import SFLean.W.ARW008.BridgeSegment

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX003

open SFLean.Full.Defs.Paths

def boundedEndpoints (R : ℝ) : Set C(Time, R3) :=
  {x | ‖x zeroTime‖ ≤ R ∧ ‖x oneTime‖ ≤ R}

theorem measurableSet_boundedEndpoints (R : ℝ) : MeasurableSet (boundedEndpoints R) := by
  exact (measurableSet_le (ContinuousMap.measurable_eval zeroTime).norm measurable_const).inter
    (measurableSet_le (ContinuousMap.measurable_eval oneTime).norm measurable_const)

def boundedArea (R : ℝ) : C(Time, R3) → R3 :=
  (boundedEndpoints R).indicator (singleArea 0)

theorem measurable_boundedArea (R : ℝ) : Measurable (boundedArea R) :=
  (area_borel 0).1.indicator (measurableSet_boundedEndpoints R)

theorem boundedArea_bridge_bound (t : Duration) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : R3,
      (∫⁻ x, ENNReal.ofReal (‖boundedArea R x‖ ^ 2) ∂singleBridge t X Y) ≤
        ENNReal.ofReal C := by
  classical
  obtain ⟨C, hC, hbound⟩ := area_endpoint_bound area_borel area_midpoint
    area_increment area_increment_bound area_convergence t R hR
  refine ⟨C, hC, ?_⟩
  intro X Y
  by_cases h : ‖X‖ ≤ R ∧ ‖Y‖ ≤ R
  · apply le_trans (lintegral_mono (fun x => ?_))
      (hbound X Y 0 h.1 h.2 (by simpa using hR.le)).2
    by_cases hx : x ∈ boundedEndpoints R
    · simp [boundedArea, hx]
    · simp [boundedArea, hx]
  · have hz : boundedArea R =ᵐ[singleBridge t X Y] 0 := by
      filter_upwards [SFLean.Full.W.PATH004.singleBridge_endpoints t X Y |>.2] with x hx
      have hn : x ∉ boundedEndpoints R := by
        simpa only [boundedEndpoints, mem_ofPred_eq, hx.1, hx.2] using h
      simp [boundedArea, hn]
    have heq : (fun x => ENNReal.ofReal (‖boundedArea R x‖ ^ 2)) =ᵐ[singleBridge t X Y]
        fun _ => 0 := by
      filter_upwards [hz] with x hx
      simp [hx]
    rw [lintegral_congr_ae heq, lintegral_zero]
    exact bot_le

theorem boundedArea_segment_bound (t : Duration) (u v : Time)
    (huv : u.val < v.val) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : R3,
      (∫⁻ x, ENNReal.ofReal (‖boundedArea R (Area.segment u v x)‖ ^ 2)
        ∂singleBridge t X Y) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hbound⟩ := boundedArea_bridge_bound
    (Area.segmentDuration t u v huv) R hR
  refine ⟨C, hC, ?_⟩
  intro X Y
  let μ := singleBridge t X Y
  let η := μ.map (fun x => (x u, x v))
  let τ := Area.segmentDuration t u v huv
  let : IsProbabilityMeasure μ :=
    (SFLean.Full.W.PATH004.singleBridge_endpoints t X Y).1
  let : IsProbabilityMeasure η := by dsimp [η]; infer_instance
  have hm : Measurable (fun x => ENNReal.ofReal (‖boundedArea R x‖ ^ 2)) :=
    ((measurable_boundedArea R).norm.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ x, ENNReal.ofReal (‖boundedArea R x‖ ^ 2)
        ∂μ.map (Area.segment u v) :=
      (lintegral_map hm (SFLean.Full.W.ARW008.segment_continuous u v).measurable).symm
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (‖boundedArea R x‖ ^ 2)
        ∂singleBridge τ z.1 z.2 ∂η := by
      rw [SFLean.Full.W.ARW008.bridge_segment_disintegration t X Y u v huv]
      exact Measure.lintegral_bind
        (SFLean.Full.W.ARW008.singleBridge_kernel_measurable τ).aemeasurable hm.aemeasurable
    _ ≤ ∫⁻ _z, ENNReal.ofReal C ∂η := lintegral_mono fun z => hbound z.1 z.2
    _ = ENNReal.ofReal C := by simp

end SFLean.Full.W.LNX003
