module

public import SFLean.Full.NCRI.ScaledNodes

@[expose] public section

/-! Proved separation of uniform parameter selection and pointwise physical realization. -/
noncomputable section
open MeasureTheory Set
namespace SFLean.Full.NCRI

theorem container_construction (s : Spatial) (hSelect : ParameterSelectionStatement s)
    (hModel : ContainerModelBridgeStatement s) : ContainerConstructionStatement s := by
  intro hs hLocal hRoute hArea hScales hVolume hShape hShapeRot hHeight hCorner hCube hDepth
    hPack hNorm hL2 _hSingle hDet hSupply
  have hInsertion : Local.SlabInsertionStatement := by
    rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_,_,_,_,_⟩
    exact h
  obtain ⟨c, hc⟩ := hSelect hs hRoute hInsertion hScales hDet hSupply
  have ht : c.t.val ≤ 1 := hc.1.1.1.2.2.2.2.1
  refine ⟨choiceDuration c, ?_, c.Dmin, hc.1.2.2.1, hc.1.2.2.2.1,
    comparisonConstant c.toGroupChoice, hc.1.2.2.2.2.1, c.H0, ?_⟩
  · dsimp [choiceDuration]
    linarith
  · have h := hModel hLocal hArea hVolume hShape hShapeRot hHeight hCorner hCube hDepth hPack hNorm hL2 c hc
    convert h using 1 <;> simp only [choiceDuration, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

end SFLean.Full.NCRI
