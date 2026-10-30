module

public import SFLean.W.SDX036.Spectral

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID414S
open SFLean.Full.Thermal.Sandwich

variable {E F I : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def mapHamiltonian (U : E ≃ₗᵢ[ℂ] F) (K : Hamiltonian E I) : Hamiltonian F I where
  basis := HilbertBasis.ofRepr (U.symm.trans K.basis.repr)
  energy := K.energy

theorem mapHamiltonian_basis (U : E ≃ₗᵢ[ℂ] F) (K : Hamiltonian E I) (i : I) :
    (mapHamiltonian U K).basis i = U (K.basis i) := rfl

theorem mapHamiltonian_regular (U : E ≃ₗᵢ[ℂ] F) (K : Hamiltonian E I)
    (hK : HeatRegular K) : HeatRegular (mapHamiltonian U K) := hK

theorem mapHamiltonian_domain (U : E ≃ₗᵢ[ℂ] F) (K : Hamiltonian E I) (f : E) :
    U f ∈ formDomain (mapHamiltonian U K) ↔ f ∈ formDomain K := by
  simp only [formDomain, mem_setOf_eq, mapHamiltonian_basis, U.inner_map_map]
  rfl

theorem mapHamiltonian_pair (U : E ≃ₗᵢ[ℂ] F) (K : Hamiltonian E I) (f g : E) :
    formPair (mapHamiltonian U K) (U f) (U g) = formPair K f g := by
  simp only [formPair, mapHamiltonian_basis, U.inner_map_map]
  rfl

theorem mapHamiltonian_heat (U : E ≃ₗᵢ[ℂ] F) (K : Hamiltonian E I)
    (hK : HeatRegular K) (u : ℝ) (hu : 0 < u) (f : E) :
    U (heat K u f) = heat (mapHamiltonian U K) u (U f) := by
  have he := SDX036.heat_intertwining K (mapHamiltonian U K) hK hK
    U.toLinearIsometry.toContinuousLinearMap (by
      intro i j hji
      change inner ℂ (U (K.basis j)) (U (K.basis i)) = 0
      rw [U.inner_map_map]
      apply K.basis.orthonormal.inner_eq_zero
      intro he
      subst j
      exact hji rfl) u hu
  exact congrArg (fun T : E →L[ℂ] F => T f) he

end SFLean.Full.W.RESID414S
