module

public import SFLean.Full.Contrib.AFD.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

def NormalizedInsertionStatement : Prop := Fix2.THM1.NormalizedInsertionStatementV2

def FrameEnergyStatement : Prop :=
  ∀ p j f w C Cins, Fix2.THM1.FrameEnergyStatementV2 p j f w C Cins

def FourierFrameStatement : Prop :=
  NormalizedInsertionStatement → FrameEnergyStatement → Fix2.THM1.FourierFrameStatementV2

def NonzeroSectorsStatement : Prop :=
  ∀ p Ccut, Fix2.THM1.NonzeroSectorsStatementV2 p Ccut

def FrameTraceStatement : Prop :=
  ∀ q : SUPT.Job, Fix2.THM1.InsertionFrameTraceStatementV2 (energy q)

def PositivePermutationStatement : Prop :=
  SUPT.ScalarFKStatement → SUPT.ProductTraceStatement → ∀ q : SUPT.Job,
    Fix2.THM1.PositivePermutationStatementV2 (energy q)

/-- The adjacent bounded-field cost needed outside a localization region. -/
def outsideDecrement (p : Parameters) (C : ℝ) : Prop :=
  ∀ J, J ≤ p.N → ∀ j, j ≤ J → ∀ W, boundedField W →
    freeEnergy p J W - C*p.alpha*(j : ℝ) ≤ freeEnergy p (J-j) W

def OutsideDecrementStatement : Prop :=
  ∀ p C, UpperIncrementStatement p C → outsideDecrement p C

end SFLean.Full.Contrib.AFD
