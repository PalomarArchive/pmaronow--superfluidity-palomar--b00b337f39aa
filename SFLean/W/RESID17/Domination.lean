module

public import SFLean.W.RESID17.Motion
public import SFLean.W.AMM13.Domination

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID17
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM12

theorem FirstHalfBridgeDominationStatement_holds :
    SFLean.Full.Contrib.AMM12.FirstHalfBridgeDominationStatement := by
  obtain ⟨H, hH, hbase, hlift⟩ := AMM13.uniform_lift_heat
  refine ⟨H, hH, ?_⟩
  intro g hg t ht ht1 B hB y z backward
  have hC := stretchedEvent_measurable hB.1
  have hCi := stretchedEvent_translationInvariant hB
  cases backward with
  | false =>
    change freeBridge g 1 (2*t) (fun _ => y) (fun _ => z)
      {w | particle w 0 ∈ B} ≤ ENNReal.ofReal (H*t^(-3/2 : ℝ))*motion (2*t) y B
    rw [← prefix_stretchedEvent hB, ← motion_stretchedEvent t ht y hB]
    exact AMM13.freeBridge_prefix_bound H hbase hlift g hg t ht ht1 y z
      (stretchedEvent B) hC
  | true =>
    change freeBridge g 1 (2*t) (fun _ => y) (fun _ => z)
      {w | reversed (particle w 0) ∈ B} ≤
        ENNReal.ofReal (H*t^(-3/2 : ℝ))*motion (2*t) z B
    rw [← suffix_stretchedEvent hB,
      AMM13.freeBridge_right_prefix g (2*t) y z (stretchedEvent B) hC hCi,
      ← motion_stretchedEvent t ht z hB]
    exact AMM13.freeBridge_prefix_bound H hbase hlift g hg t ht ht1 z y
      (stretchedEvent B) hC

end SFLean.Full.W.RESID17
