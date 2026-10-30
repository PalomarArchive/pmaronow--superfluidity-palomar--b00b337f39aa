module

public import SFLean.Full.Contrib.CRM14.HeatAction
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_Kernel

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CRM14


open MeasureTheory Set
open scoped ENNReal

open SFLean.Full.Thermal.Energy

/-- Positive-time action on a supplied distinguished weak eigenvector.
The kernel and law are fixed. Rowwise integrability follows from
`SFLean.Full.W.CRM14.oldKernel_action_integrable`.
This node contains no minmax level, partition or trace assertion. -/
def P_Contrib_CRM14_DistinguishedHeatActionStatement : Prop :=
  SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKStatement → _root_.SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement → SFLean.Full.Contrib.UFK.BasisStatement →
  ∀ q : _root_.SFLean.Full.Contrib.SUPC.Job, _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CRM.energyParameters q) → ∀ n E v,
    _root_.SFLean.Full.Contrib.CRM.DistinguishedBasis (_root_.SFLean.Full.Contrib.CRM.energyParameters q) n E v → ∀ t : ℝ, 0 < t → ∀ k,
      ∀ᵐ X ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CRM.energyParameters q).geometry (n+1),
        (∫ Y, (_root_.SFLean.Full.W.CRM14.oldKernel (_root_.SFLean.Full.Contrib.CRM.coordinates (_root_.SFLean.Full.Contrib.SUPC.region q))
          (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CRM.energyParameters q)) n t X Y : ℂ) * (v k).1 Y
          ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CRM.energyParameters q).geometry (n+1)) =
            (_root_.Real.exp (-t * E k) : ℂ) * (v k).1 X

end SFLean.Full.Contrib.UFK
