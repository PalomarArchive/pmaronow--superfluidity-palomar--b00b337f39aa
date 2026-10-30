module

public import SFLean.Full.Contrib.CRM.Kernel
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CRM


open MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Thermal.Energy

/-- The approved scalar theorem transported to the labelled compact smooth closure. -/
def P_Contrib_CRM_LabelledFKStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → ∀ U : _root_.Set _root_.SFLean.Full.Thermal.Energy.Point, _root_.SFLean.Full.Thermal.Energy.geometryValid (.container U) →
    ∀ r j, 0 < r → _root_.SFLean.Full.Contrib.BHYP.KernelEnergyStatement (_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) j)
      (_root_.SFLean.Full.Contrib.CRM.labelledJets U r j) _root_.SFLean.Full.Operators.kinetic
      (fun t X Y => ((_root_.SFLean.Full.Contrib.CRM.zeroKernel (.container U)).labelled r j (fun _ => 0) t.val X Y : ℂ)) 0

def P_Contrib_CRM_SymmetricTraceStatement : Prop :=
  SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKStatement → _root_.SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement → _root_.SFLean.Full.Contrib.CRM.ConfigurationLawStatement →
  SFLean.Full.Contrib.UFK.BasisStatement →
  ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job, _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CRM.energyParameters q) →
    (∃ d : _root_.SFLean.Full.Thermal.Energy.ThermalData (_root_.SFLean.Full.Contrib.CRM.energyParameters q).geometry,
      _root_.SFLean.Full.Thermal.Energy.MinmaxBasisStatement (_root_.SFLean.Full.Contrib.CRM.energyParameters q) d) →
    _root_.SFLean.Full.Thermal.Energy.HeatSummabilityStatement (_root_.SFLean.Full.Contrib.CRM.energyParameters q) →
    ∀ j, _root_.SFLean.Full.Thermal.Energy.nonzeroSector (_root_.SFLean.Full.Contrib.CRM.energyParameters q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q)) j →
      _root_.SFLean.Full.Thermal.Energy.partition (_root_.SFLean.Full.Contrib.CRM.energyParameters q) j (fun _ => 0) = _root_.SFLean.Full.Contrib.CRM.fullTrace (_root_.SFLean.Full.Contrib.CRM.energyParameters q) j

def P_Contrib_CRM_DistinguishedTraceStatement : Prop :=
  SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKStatement → _root_.SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement → _root_.SFLean.Full.Contrib.CRM.ConfigurationLawStatement →
  SFLean.Full.Contrib.UFK.BasisStatement → _root_.SFLean.Full.Contrib.CRM.DistinguishedMinmaxStatement →
  ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job, _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CRM.energyParameters q) → ∀ n E v,
    _root_.SFLean.Full.Contrib.CRM.DistinguishedBasis (_root_.SFLean.Full.Contrib.CRM.energyParameters q) n E v →
      _root_.SFLean.Full.Thermal.Energy.distinguishedPartition (_root_.SFLean.Full.Contrib.CRM.energyParameters q) (n+1) (fun _ => 0) =
        _root_.SFLean.Full.Contrib.CRM.fixedTrace (_root_.SFLean.Full.Contrib.CRM.energyParameters q) (n+1) (by omega)

end SFLean.Full.Contrib.UFK
