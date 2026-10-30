module

public import SFLean.Full.Contrib.RESID222.TraceNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.RESID328
open SFLean.Full.Thermal.Energy

/-- Only square integrability of almost every unaveraged half-time row.
No projection, carrier membership, weak eigenvector, or coefficient is asserted. -/
def LabelledHalfRowMemLpStatement : Prop :=
  SUPT.ProductTraceStatement → ∀ p : Parameters, parametersValid p →
    ∀ h : HeatKernelData p.geometry,
      SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
      KernelPositivityStatement p.geometry h →
      ∀ n : ℕ, 1 ≤ n → ∀ W, boundedField W →
      (∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) →
      ∀ᵐ X ∂configLaw p.geometry (n+1),
        MemLp (fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ))
          2 (configLaw p.geometry (n+1))

end SFLean.Full.Contrib.RESID328
