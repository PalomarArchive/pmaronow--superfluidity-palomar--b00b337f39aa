module

public import SFLean.Full.Contrib.ACAL.Quantum

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.ACAL

def ShellMasksStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ SFLean.Full.Thermal.Spatial.ShellMasksStatement C
def LatticeWeightsStatement : Prop := SFLean.Full.Fix2.THM1.LatticeWeightsStatementV2
def ShellPenaltyStatement : Prop :=
  WeakBasisStatement →
  ShellMasksStatement → KineticEntropyStatement →
  ∀ Cinc, SFLean.Full.Fix2.THM1.ShellPenaltyStatementV2 Cinc
def ShellAverageStatement : Prop := LatticeWeightsStatement → SFLean.Full.Fix2.THM1.AveragedPenaltyStatementV2
def SquareCompletionStatement : Prop := LatticeWeightsStatement → SFLean.Full.Fix2.THM1.ExpectedSquareStatementV2
def SpatialObservablesStatement : Prop :=
  KineticEntropyStatement → LatticeWeightsStatement →
  ∀ p, SFLean.Full.Fix2.THM1.SpatialObservablesStatementV2 p
def CloseComparisonStatement : Prop := SFLean.Full.Fix2.THM1.CloseComparisonStatementV2
def CloseGradientStatement : Prop := SFLean.Full.Fix2.THM1.CloseGradientStatementV2
def CloseTiltStatement : Prop :=
  TiltPositionStatement → HalfKernelStatement →
  ∀ p d b a C Cgrad C0 B,
    SFLean.Full.Fix2.THM1.CloseTiltExpectationStatementV2 p d b a C Cgrad C0 B
def CloseMomentStatement : Prop :=
  ∀ p d b B A, SFLean.Full.Fix2.THM1.CloseMomentStatementV2 p d b B A

end SFLean.Full.Contrib.ACAL
