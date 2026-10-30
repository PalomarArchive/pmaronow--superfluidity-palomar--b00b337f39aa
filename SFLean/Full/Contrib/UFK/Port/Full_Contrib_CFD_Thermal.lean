module

public import SFLean.Full.Contrib.CFD.Thermal
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CFD


open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy

def P_Contrib_CFD_PositivePermutationStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → _root_.SFLean.Full.Contrib.CFD.ContainerCoreStatement → ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job,
    _root_.SFLean.Full.Fix2.THM1.PositivePermutationStatementV2 (_root_.SFLean.Full.Contrib.CFD.energy q)

end SFLean.Full.Contrib.UFK
