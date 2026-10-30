module

public import SFLean.Full.Area.AlgebraProofs
public import SFLean.Full.Area.PartitionNodes

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace SFLean.Full.W.ARW031
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem BridgeCorrectionLimitStatement_holds :
    SFLean.Full.Area.BridgeCorrectionLimitStatement := by
  intro hfinite havg w hw t X Y a
  have hcont : Continuous (fun v : R3 =>
      (1/2 : ℝ) • cross3 (X-a) (Y-X) +
        Real.sqrt (2*t.val) • cross3 v (Y-X-Real.sqrt (2*t.val) • w oneTime) +
        (Real.sqrt (2*t.val)/2) • cross3 (Y-X) (w oneTime)) := by
    unfold cross3
    simp only [cross_apply]
    fun_prop
  have hlim := hcont.continuousAt.tendsto.comp (havg w).2
  change Tendsto _ atTop (𝓝 (bridgeCorrection t X Y a w)) at hlim
  rw [show (fun m => singleLeftSum m a (bridgePath t X Y w) -
      (2*t.val) • singleLeftSum m 0 w) =
      (fun m => finiteBridgeCorrection m t X Y a w) from
        funext (fun m => hfinite w hw m t X Y a)]
  exact hlim

theorem BridgeConvergenceEquivalenceStatement_holds :
    SFLean.Full.Area.BridgeConvergenceEquivalenceStatement := by
  intro hfinite havg hlimit w hw t X Y a
  have hc := hlimit hfinite havg w hw t X Y a
  have ht : (2*t.val : ℝ) ≠ 0 := ne_of_gt (mul_pos (by norm_num) t.property)
  have forward (hwc : converges 0 w) :
      Tendsto (fun m => singleLeftSum m a (bridgePath t X Y w)) atTop
        (𝓝 ((2*t.val) • singleArea 0 w + bridgeCorrection t X Y a w)) := by
    have h := ((singleArea_tendsto hwc).const_smul (2*t.val)).add hc
    simpa only [add_sub_cancel] using h
  refine ⟨⟨?_, fun h => ⟨_, forward h⟩⟩, ?_⟩
  · rintro ⟨v, hv⟩
    have h := (hv.sub hc).const_smul ((2*t.val)⁻¹)
    refine ⟨(2*t.val)⁻¹ • (v-bridgeCorrection t X Y a w), ?_⟩
    simpa only [sub_sub_cancel, smul_smul, inv_mul_cancel₀ ht, one_smul] using h
  · intro h
    exact singleArea_eq_of_tendsto (forward h)

end SFLean.Full.W.ARW031
