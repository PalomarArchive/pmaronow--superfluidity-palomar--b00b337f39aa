module

public import SFLean.Full.Thermal.Sandwich.Definitions

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Contrib.RESID4
open SFLean.Full.Thermal.Sandwich

/-- Heat pairing invariance for every unitary preserving spectral energy blocks.
Each member of any finite permutation subgroup can be used independently. -/
def UnitaryHeatPairingStatement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Hamiltonian H ℕ), HeatRegular K → ∀ U : H ≃ₗᵢ[ℂ] H,
    (∀ i j, K.energy j ≠ K.energy i → inner ℂ (K.basis j) (U (K.basis i)) = 0) →
    ∀ t : ℝ, 0 < t → ∀ u w : H,
      (∑' k, (Real.exp (-t*K.energy k) : ℂ) *
        inner ℂ (U u) (K.basis k) * inner ℂ (K.basis k) (U w)) =
      ∑' k, (Real.exp (-t*K.energy k) : ℂ) *
        inner ℂ u (K.basis k) * inner ℂ (K.basis k) w

end SFLean.Full.Contrib.RESID4
