module

public import SFLean.Full.Normal.CycleBridge
public import SFLean.Full.Cycles.Vocabulary

@[expose] public section

/-! Corrected NINS interfaces for the actual endpoint-permutation cycles.
The cycle extraction is fixed in each proposition, as in P:1732–1760.
-/
noncomputable section
namespace SFLean.Full.Fix2.NINS

/-- Lemma 4.3(ii), P:1751–1760, for the canonical permutation cycles. -/
def L4WindingSumStatementV2 : Prop :=
  SFLean.Normal.Lemma43iiStatement
    (SFLean.Full.Normal.gas SFLean.Full.Cycles.cycles)

/-- Theorem 4.5(a), P:1782–1793: the canonical winding count is measurable. -/
def L4CountMeasurableStatementV2 : Prop :=
  SFLean.Normal.CycleCountMeasurableStatement
    (SFLean.Full.Normal.gas SFLean.Full.Cycles.cycles)

/-- Lemma 4.2, P:1734–1745, with actual cycles and path partition masses. -/
def PathCycleInequalityStatementV2 : Prop :=
  SFLean.Normal.Lemma42Statement
    (SFLean.Full.Normal.pathGas SFLean.Full.Cycles.cycles)

end SFLean.Full.Fix2.NINS
