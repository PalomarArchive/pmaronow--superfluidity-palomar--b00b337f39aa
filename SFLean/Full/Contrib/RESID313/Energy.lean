module

public import SFLean.Full.Contrib.WSFK.Residuals

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace SFLean.Full.Contrib.RESID313

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The energy characterization before choosing a spectral realization. -/
def EnergyFamily (D : Set H) (q : H → ℝ) (P : ℝ → H →L[ℂ] H) (M : ℝ) : Prop :=
  P 0 = 1 ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)) ∧
    (∀ g, Continuous (fun t : ℝ => P (max 0 t) g)) ∧
    (∀ t, 0 ≤ t → IsSelfAdjoint (P t)) ∧
    (∀ t, 0 ≤ t → ∀ g, ‖P t g‖ ≤ Real.exp (M*t) * ‖g‖) ∧
    (∀ g : H,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖g‖^2 - Real.exp (-M*t) * (inner ℂ g (P t g)).re ≤ C*t) ↔ g ∈ D) ∧
    (∀ g ∈ D,
      Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (P t g)).re))
        (𝓝[>] 0) (𝓝 (q g)))

end SFLean.Full.Contrib.RESID313
