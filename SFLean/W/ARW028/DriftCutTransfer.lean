module

public import SFLean.W.ARW028.DriftIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace SFLean.Full.W.ARW028
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem segment_drift_area (ht : TrapezoidAverageStatement) (u r : Time)
    (w : Path) (hw : converges 0 (segment u r w)) (c : ℝ) (v h a : R3) :
    converges a (segment u r (driftPath c v h w)) ∧
      singleArea a (segment u r (driftPath c v h w)) =
        c^2 • singleArea 0 (segment u r w) +
          (driftPrimitive c v h a w r-driftPrimitive c v h a w u) := by
  rw [segment_drift]
  have hd := drift_area ht (segment u r w) hw c (v+u.val • h) ((r.val-u.val) • h) a
  exact ⟨hd.1, hd.2.trans (congrArg (fun z => c^2 • singleArea 0 (segment u r w)+z)
    (primitive_segment u r c v h a w))⟩

theorem DriftCutTransferStatement_holds : SFLean.Full.Area.DriftCutTransferStatement := by
  intro _ ht _ _ n p hp w hw c v h a
  have hd := drift_area ht w (hw 0).1 c v h a
  have hs (k : Fin n) := segment_drift_area ht (p k.castSucc) (p k.succ) w
    ((hw 0).2.1 k) c v h a
  refine ⟨hd.1, fun k => (hs k).1, ?_⟩
  rw [hd.2]
  unfold pieceArea
  simp_rw [(hs _).2]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_differences (fun k => driftPrimitive c v h a w (p k)), hp.1, hp.2.1]
  exact congrArg (fun z => c^2 • z+
    (driftPrimitive c v h a w oneTime-driftPrimitive c v h a w zeroTime)) (hw 0).2.2

end SFLean.Full.W.ARW028
