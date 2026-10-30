module

public import SFLean.Full.Normal.Targets

@[expose] public section

/-! Mathlib-based Chapter 4 and Theorem 1.5 targets, with the concrete gas adapter. -/
noncomputable section
namespace SFLean.Full.Normal

def LemNormalRatioStatement : Prop := InsertionRatioStatement

def ThmNormalFiniteStatement (C : CycleMap) : Prop :=
  SFLean.Normal.ThmNormalFiniteStatementV2 (gas C)

end SFLean.Full.Normal
