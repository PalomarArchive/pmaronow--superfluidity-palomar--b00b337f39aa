module

public import SFLean.Full.Fix2.THM2.Physical

@[expose] public section

noncomputable section
namespace SFLean.Full.Fix2.THM2
open SFLean.Full.Thermal.Slab

def BridgeCutoffStatementV2 (s : Spatial) : Prop :=
  spatialRanges s → regularityBudget s → BridgeCutoffStatement s
def TwoLegCutoffStatementV2 (s : Spatial) : Prop :=
  spatialRanges s → regularityBudget s → TwoLegCutoffStatement s
def CutoffTestTailStatementV2 (s : Spatial) (j : Fin 3) : Prop :=
  spatialRanges s → regularityBudget s → CutoffTestTailStatement s j
def MeshMeanBoundStatementV2 (s : Spatial) : Prop :=
  spatialRanges s → regularityBudget s → CubicIntegrabilityStatement → MeshMeanBoundStatement s

theorem freeMotion_from_testsV2 (s : Spatial) (hs : spatialRanges s) (hr : regularityBudget s)
    (h : ∀ j : Fin 3, CutoffTestTailStatementV2 s j) : FreeMotionCutoffStatement s :=
  freeMotion_from_tests s (fun j => h j hs hr)

theorem freeCutoffs_assemblyV2 (s : Spatial) (hs : spatialRanges s) (hr : regularityBudget s)
    (hm : FreeMotionCutoffStatement s) (hb : BridgeCutoffStatementV2 s)
    (h2 : TwoLegCutoffStatementV2 s) (hc : ConfinementStatement) : FreeCutoffsStatement s :=
  freeCutoffs_assembly s hm (hb hs hr) (h2 hs hr) hc

theorem bridgeCutoff_from_transferV2 (s : Spatial) (hg : GaussianMaximumStatement)
    (hm : FreeMotionCutoffStatement s) (h : BridgeDriftTransferStatement s) :
    BridgeCutoffStatementV2 s := fun hs hr => h hs hr hg hm

theorem twoLegCutoff_from_transferV2 (s : Spatial) (hg : GaussianMaximumStatement)
    (hm : FreeMotionCutoffStatement s) (h : TwoLegDriftTransferStatement s) :
    TwoLegCutoffStatementV2 s := fun hs hr => h hs hr hg hm

theorem cutoffTests_assemblyV2 (s : Spatial) (hg : GaussianMaximumStatement)
    (hi : CubicIntegrabilityStatement) (hm : MeshMeanBoundStatementV2 s)
    (hc : MeshCenteredUniformStatement s) (h0 : MaximumTailFromGaussianStatement s)
    (h1 : MeanTailFromMomentsStatement s) (h2 : WindowTailFromGaussianStatement s) :
    ∀ j : Fin 3, CutoffTestTailStatementV2 s j := by
  intro j hs hr
  fin_cases j
  · exact h0 hs hg
  · exact h1 hs hr (hm hs hr hi) hc
  · exact h2 hs hg

end SFLean.Full.Fix2.THM2
