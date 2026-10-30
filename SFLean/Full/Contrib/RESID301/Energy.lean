module

public import SFLean.Full.Contrib.BHYP.FeynmanKac

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace SFLean.Full.Contrib.RESID301
open Operators

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

/-- The energy part of the scalar foundation, without a kernel representative. -/
def FormEnergyFamily (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (P : ℝ → physicalSpace D →L[ℂ] physicalSpace D) (M : ℝ) : Prop :=
  P 0 = 1 ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)) ∧
    (∀ g, Continuous (fun t : ℝ => P (max 0 t) g)) ∧
    (∀ t, 0 ≤ t → IsSelfAdjoint (P t)) ∧
    (∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (M*t) * ‖g‖) ∧
    (∀ g : physicalSpace D,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖g‖^2 - Real.exp (-M*t) * (inner ℂ g (P t g)).re ≤ C*t) ↔
      ∃ u ∈ D, scalar u = (g : H)) ∧
    (∀ u ∈ D, ∀ g : physicalSpace D, scalar u = (g : H) →
      Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (P t g)).re))
        (𝓝[>] 0) (𝓝 (q u)))

end SFLean.Full.Contrib.RESID301
