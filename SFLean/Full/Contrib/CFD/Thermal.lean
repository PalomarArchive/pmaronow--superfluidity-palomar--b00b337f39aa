module

public import SFLean.Full.Contrib.CFD.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy

def NormalizedInsertionStatement : Prop := AFD.NormalizedInsertionStatement
def FrameEnergyStatement : Prop := AFD.FrameEnergyStatement
def FourierFrameStatement : Prop := AFD.FourierFrameStatement
def NonzeroSectorsStatement : Prop := AFD.NonzeroSectorsStatement
def OutsideDecrementStatement : Prop := AFD.OutsideDecrementStatement

def VolumeOrbitalStatement : Prop :=
  ∀ q : SUPC.Job, SUPC.ShapeRange q → Thermal.Energy.VolumeOrbitalStatement (energy q)

def FrameTraceStatement : Prop :=
  ∀ p : Parameters, Fix2.THM1.InsertionFrameTraceStatementV2 p

def PositivePermutationStatement : Prop :=
  BHYP.FeynmanKacStatement → ContainerCoreStatement → ∀ q : SUPC.Job,
    Fix2.THM1.PositivePermutationStatementV2 (energy q)

end SFLean.Full.Contrib.CFD
