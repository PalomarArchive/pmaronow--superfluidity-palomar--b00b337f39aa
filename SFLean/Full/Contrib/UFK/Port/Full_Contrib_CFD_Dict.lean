module

public import SFLean.Full.Contrib.CFD.Dict
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CFD


open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy

def P_Contrib_CFD_FieldRowsStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → _root_.SFLean.Full.Contrib.CFD.ContainerCoreStatement →
    ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job, _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CFD.energy q) →
    ∀ d : _root_.SFLean.Full.Thermal.Energy.ThermalData (_root_.SFLean.Full.Contrib.CFD.energy q).geometry, _root_.SFLean.Full.Thermal.Energy.MinmaxBasisStatement (_root_.SFLean.Full.Contrib.CFD.energy q) d →
    _root_.SFLean.Full.Thermal.Energy.HeatSummabilityStatement (_root_.SFLean.Full.Contrib.CFD.energy q) → _root_.SFLean.Full.Contrib.CFD.rowsAt (_root_.SFLean.Full.Contrib.CFD.energy q) d

def P_Contrib_CFD_FieldConvolutionStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job, _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CFD.energy q) →
    _root_.SFLean.Full.Contrib.CFD.convolutionAt (_root_.SFLean.Full.Contrib.CFD.energy q)

end SFLean.Full.Contrib.UFK
