module

public import SFLean.Full.Contrib.AMM24.HalfKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM24

open SFLean.Full.Contrib.AMM
open SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

theorem symmetricMixedKernel_diagonal (a : Application) (W : R3 → ℝ) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (X : Start a.q.N) :
    symmetricMixedKernel a W u σ σ X X =
      (a.q.N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin a.q.N),
        if (∀ i, σ (π i) = σ i) then
          mixedFieldKernel a W u σ X (fun i => X (π i)) else 0 := by
  classical
  unfold symmetricMixedKernel
  congr 1
  calc
    _ = ∑ π : Equiv.Perm (Fin a.q.N),
        if (∀ i, σ (π.symm i) = σ i) then
          mixedFieldKernel a W u σ X (fun i => X (π.symm i)) else 0 := by
      apply Finset.sum_congr rfl
      intro π _
      have hp : (∀ i, σ i = σ (π i)) ↔ (∀ i, σ (π.symm i) = σ i) := by
        constructor
        · intro h i
          simpa using h (π.symm i)
        · intro h i
          simpa using h (π i)
      simp only [hp]
    _ = _ := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin a.q.N)))
      (fun π => if (∀ i, σ (π i) = σ i) then
        mixedFieldKernel a W u σ X (fun i => X (π i)) else 0)

theorem coloredLoop_eq_diagonal (a : Application) (W : R3 → ℝ) :
    coloredLoop a W = symmetricDiagonal a W
      (SFLean.Full.Thermal.Slab.beta (SFLean.Full.Contrib.SUPT.native a.q)) := by
  have hc : (a.q.N.factorial : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    exact_mod_cast Nat.factorial_ne_zero a.q.N
  unfold coloredLoop symmetricDiagonal
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_congr
  intro X
  simp only [symmetricMixedKernel_diagonal, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

end SFLean.Full.W.AMM24
