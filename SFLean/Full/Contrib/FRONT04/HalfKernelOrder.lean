module

public import SFLean.Full.Contrib.CCAL69.TraceData

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.Contrib.FRONT04
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL69

/-- Product-law order of the supplied labelled half-time kernel in every
nonempty bounded-field sector. -/
def HalfKernelNonnegativityStatement : Prop :=
  ∀ (p : Parameters), parametersValid p → ∀ h : HeatKernelData p.geometry,
    SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
    ∀ n W, boundedField W →
    (∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) →
    ∀ᵐ X ∂configLaw p.geometry (n+1), ∀ᵐ Y ∂configLaw p.geometry (n+1),
      0 ≤ halfKernel p h n W X Y

end SFLean.Full.Contrib.FRONT04
