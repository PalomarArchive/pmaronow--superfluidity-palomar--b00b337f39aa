module

public import SFLean.W.CRM14.Kernel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.CRM14
open SFLean.Full.Thermal.Energy

/-- Positive-time action on a supplied distinguished weak eigenvector.
The kernel and law are fixed. Rowwise integrability follows from
`SFLean.Full.W.CRM14.oldKernel_action_integrable`.
This node contains no minmax level, partition or trace assertion. -/
def DistinguishedHeatActionStatement : Prop :=
  CRM.LabelledFKStatement → CRM.NativeKernelBoundsStatement → BHYP.FeynmanKacStatement →
  ∀ q : SUPC.Job, parametersValid (CRM.energyParameters q) → ∀ n E v,
    CRM.DistinguishedBasis (CRM.energyParameters q) n E v → ∀ t : ℝ, 0 < t → ∀ k,
      ∀ᵐ X ∂configLaw (CRM.energyParameters q).geometry (n+1),
        (∫ Y, (SFLean.Full.W.CRM14.oldKernel (CRM.coordinates (SUPC.region q))
          (radius (CRM.energyParameters q)) n t X Y : ℂ) * (v k).1 Y
          ∂configLaw (CRM.energyParameters q).geometry (n+1)) =
            (Real.exp (-t * E k) : ℂ) * (v k).1 X

end SFLean.Full.Contrib.CRM14
