module

public import SFLean.W.SDX036.Spectral

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.SDX036

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}
  (B : ColorGeometry X N C) {J : Assignment N C → Type*}

theorem inner_single (σ : Assignment N C)
    (f : MeasureTheory.Lp ℂ 2 (B.law.restrict (colorAllowed B σ)))
    (g : ColoredLabelled B) :
    inner ℂ (PiLp.single 2 σ f) g = inner ℂ f (g σ) := by
  classical
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    rw [PiLp.single_eq_of_ne 2 hτ]
    simp
  · simp

theorem single_basis_mem_formDomain
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ))
    (hsector : SectorFormRealization B L K) (σ : Assignment N C) (j : J σ) :
    PiLp.single 2 σ ((K σ).basis j) ∈ formDomain L := by
  classical
  apply (hsector.1 _).mpr
  intro τ
  by_cases hτ : τ = σ
  · subst τ
    simpa using basis_mem_formDomain (K σ) j
  · rw [PiLp.single_eq_of_ne 2 hτ]
    exact zero_mem_formDomain (K τ)

theorem sector_basis_energy_coefficient
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ))
    (hsector : SectorFormRealization B L K) (i : Σ σ, J σ)
    (σ : Assignment N C) (j : J σ) :
    (L.energy i : ℂ) * inner ℂ ((K σ).basis j) (L.basis i σ) =
      ((K σ).energy j : ℂ) * inner ℂ ((K σ).basis j) (L.basis i σ) := by
  classical
  have he := hsector.2 (PiLp.single 2 σ ((K σ).basis j))
    (single_basis_mem_formDomain B L K hsector σ j)
    (L.basis i) (basis_mem_formDomain L i)
  rw [formPair_basis_right, inner_single] at he
  rw [he]
  rw [← formPair_basis_left]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    rw [PiLp.single_eq_of_ne 2 hτ]
    simp [formPair]
  · simp

theorem sector_basis_coefficient_zero
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ))
    (hsector : SectorFormRealization B L K) (i : Σ σ, J σ)
    (σ : Assignment N C) (j : J σ) (hne : (K σ).energy j ≠ L.energy i) :
    inner ℂ ((K σ).basis j) (L.basis i σ) = 0 := by
  have he := sector_basis_energy_coefficient B L K hsector i σ j
  have hz : ((L.energy i : ℂ) - ((K σ).energy j : ℂ)) *
      inner ℂ ((K σ).basis j) (L.basis i σ) = 0 := by
    rw [sub_mul, he, sub_self]
  apply (mul_eq_zero.mp hz).resolve_left
  exact sub_ne_zero.mpr (by exact_mod_cast hne.symm)

theorem DirectSumHeatStatement_holds
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ)) :
    SFLean.Full.Thermal.Sandwich.DirectSumHeatStatement B L K := by
  intro hsector hL hK t ht f σ
  rcases ht.eq_or_lt with rfl | ht
  · simp [heat]
  · have h := heat_intertwining L (K σ) hL (hK σ)
      (PiLp.proj 2 (fun τ : Assignment N C =>
        MeasureTheory.Lp ℂ 2 (B.law.restrict (colorAllowed B τ))) σ)
      (fun i j hne => sector_basis_coefficient_zero B L K hsector i σ j hne) t ht
    exact DFunLike.congr_fun h f

end SFLean.Full.W.SDX036
