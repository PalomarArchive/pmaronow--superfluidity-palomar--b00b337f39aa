module

public import SFLean.Full.Contrib.CCAL.Model

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CCAL
open SFLean.Full.Thermal.Energy

/-- The bounded-field labelled FK binding, with the full spectral resolution. -/
def ContainerKernelStatement : Prop :=
  ContainerJetDictionaryStatement → BHYP.FeynmanKacStatement →
    ∀ U : Set SFLean.Full.Challenge.V2.Stiffness.Paths.R3,
      geometryValid (.container (pointEquiv ⁻¹' U)) →
        ∃ h : HeatKernelData (.container (pointEquiv ⁻¹' U)),
          SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 (.container (pointEquiv ⁻¹' U)) h ∧
          KernelPositivityStatement (.container (pointEquiv ⁻¹' U)) h

/-- One shared positive-time trace job for both geometries. -/
def SymmetricTraceStatement : Prop :=
  ∀ p h, SFLean.Full.Fix2.THM1.SymmetricKernelTraceStatementV2 p h

/-- One shared old-label projection trace job for both geometries. -/
def DistinguishedTraceStatement : Prop :=
  ∀ p h, SFLean.Full.Fix2.THM1.DistinguishedTraceStatementV2 p h

def PositivePermutationStatement : Prop :=
  ContainerKernelStatement → SymmetricTraceStatement → DistinguishedTraceStatement →
    ContainerJetDictionaryStatement → BHYP.FeynmanKacStatement →
      ∀ q : SUPC.Job, SUPC.ShapeRange q →
        SFLean.Full.Fix2.THM1.PositivePermutationStatementV2 (energyParameters q)

end SFLean.Full.Contrib.CCAL
