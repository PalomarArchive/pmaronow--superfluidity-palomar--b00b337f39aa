module

public import SFLean.Full.Contrib.ACAL37.KernelNodes

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.RESID209

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- A sufficient convergence guard for the literal complex series defining the kernel. -/
def HalfKernelSectionsStatementV3 : Prop :=
  ∀ (g : Geometry) (j : ℕ) (r : ℝ) (γ : State g j),
    stateValid r univ γ → finiteKinetic γ →
    Summable (fun k => Real.sqrt (γ.weight k) * ‖γ.vector k‖) →
    ∃ v : Config j → Jet g j,
      MemLp v 2 (configLaw g j) ∧
      (∀ᵐ Z ∂configLaw g j, v Z ∈ formDomain g r j univ true) ∧
      (∀ᵐ Z ∂configLaw g j, (v Z).1 =ᵐ[configLaw g j] fun X => halfKernel γ X Z) ∧
      ∀ f : Config j → ℝ, Measurable f → (∃ C : ℝ, ∀ Z, |f Z| ≤ C) →
        (∫ Z, f Z * ‖(v Z).1‖ ^ 2 ∂configLaw g j) = expect γ f

end SFLean.Full.Contrib.RESID209
