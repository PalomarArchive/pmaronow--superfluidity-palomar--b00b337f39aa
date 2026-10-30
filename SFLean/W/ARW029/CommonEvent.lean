module

public import SFLean.Full.Area.PartitionNodes
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.Tactic.Abel

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.ARW029

open SFLean.Full.Defs.Paths SFLean.Full.Area

/-- The bridge map is an affine time drift of its input path. -/
theorem bridgePath_eq_driftPath (t : Duration) (X Y : R3) (w : Path) :
    bridgePath t X Y w =
      driftPath (Real.sqrt (2 * t.val)) X
        (Y - X - Real.sqrt (2 * t.val) • w oneTime) w := by
  apply ContinuousMap.ext
  intro s
  change X + s.val • (Y - X) + Real.sqrt (2 * t.val) • (w s - s.val • w oneTime) =
    X + s.val • (Y - X - Real.sqrt (2 * t.val) • w oneTime) +
      Real.sqrt (2 * t.val) • w s
  simp only [smul_sub, smul_smul]
  rw [mul_comm s.val (Real.sqrt (2 * t.val))]
  abel

/-- A single measurable Wiener event supports all bridge parameters at the fixed cuts. -/
theorem CommonEventConstructionStatement_holds :
    SFLean.Full.Area.CommonEventConstructionStatement := by
  intro _hBorel hAlg hW hPart hSeg hCut hAdd hPoly hFinite hTrap _hLimit _hEquiv hDrift n p hp
  have hbase : ∀ᵐ w ∂wiener3, ∀ a : R3,
      converges a w ∧
        (∀ k : Fin n, converges a (segment (p k.castSucc) (p k.succ) w)) ∧
        singleArea a w = pieceArea p a w := by
    filter_upwards [hW.1, hCut hAlg hW hSeg n p hp,
      hAdd hPart hCut hAlg hW hSeg hPoly n p hp] with w hw hc ha
    intro a
    exact ⟨⟨singleArea a w, hw.2 a⟩, hc a, ha a⟩
  rcases hbase.exists_measurable_mem with ⟨E, hEae, hEm, hE⟩
  refine ⟨E, hEm, mem_ae_iff.mp hEae, ?_⟩
  intro w hw t X Y a
  rw [bridgePath_eq_driftPath]
  exact hDrift hFinite hTrap hAlg hPoly n p hp w (hE w hw) _ _ _ _

end SFLean.Full.W.ARW029
