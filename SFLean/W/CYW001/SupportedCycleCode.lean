module

public import SFLean.Full.Cycles.CountingNodes
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace SFLean.Full.W.CYW001

open Equiv

/-- On a nontrivial finite type, one orbit is exactly the full cycle type. -/
theorem sameCycle_all_iff_cycleType {α : Type*} [DecidableEq α]
    [Fintype α] [Nontrivial α]
    (ρ : Perm α) :
    (∀ i j, ρ.SameCycle i j) ↔ ρ.cycleType = {Fintype.card α} := by
  classical
  constructor
  · intro h
    have hm : ∀ i, ρ i ≠ i := by
      intro i hi
      obtain ⟨j, hj⟩ := exists_ne i
      exact hj ((h i j).eq_of_left hi).symm
    obtain ⟨i⟩ := (inferInstance : Nonempty α)
    have hc : ρ.IsCycle := ⟨i, hm i, fun {j} _ => h i j⟩
    have hs : ρ.support = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro j
      exact Perm.mem_support.mpr (hm j)
    simpa only [hs, Finset.card_univ] using hc.cycleType
  · intro h
    have hc : ρ.IsCycle := Perm.card_cycleType_eq_one.mp (by rw [h]; simp)
    have hs : ρ.support = Finset.univ := by
      apply (Finset.card_eq_iff_eq_univ ρ.support).mp
      have hsum := ρ.sum_cycleType
      rw [h] at hsum
      simpa using hsum.symm
    intro i j
    apply hc.sameCycle
    · exact Perm.mem_support.mp (by rw [hs]; exact Finset.mem_univ i)
    · exact Perm.mem_support.mp (by rw [hs]; exact Finset.mem_univ j)

open scoped Classical in
/-- There are `(card α - 1)!` permutations with one orbit on a nonempty finite type. -/
theorem card_singleOrbit {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] :
    Fintype.card {ρ : Perm α // ∀ i j, ρ.SameCycle i j} =
      (Fintype.card α - 1).factorial := by
  classical
  rcases subsingleton_or_nontrivial α with h | h
  · have := h
    obtain ⟨i⟩ := (inferInstance : Nonempty α)
    have hc : Fintype.card α = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨i, fun j => Subsingleton.elim j i⟩
    have he : ∀ ρ : Perm α, ∀ i j, ρ.SameCycle i j :=
      fun ρ i j => (Subsingleton.elim i j).sameCycle ρ
    simp [Fintype.card_subtype, he, hc]
  · have := h
    rw [Fintype.card_subtype]
    simp_rw [sameCycle_all_iff_cycleType]
    rw [Perm.card_of_cycleType_singleton
      (by have := Fintype.one_lt_card (α := α); omega) le_rfl]
    simp

/-- The finite count gives the required code for each nonempty support. -/
theorem SupportedCycleCodeStatement_holds :
    SFLean.Full.Cycles.SupportedCycleCodeStatement := by
  classical
  intro N S hS
  obtain ⟨i, hi⟩ := hS
  have : Nonempty S := ⟨⟨i, hi⟩⟩
  change Nonempty ({ρ : Perm S // ∀ i j, ρ.SameCycle i j} ≃
    Perm (Fin (S.card - 1)))
  apply Fintype.card_eq.mp
  rw [card_singleOrbit, Fintype.card_perm, Fintype.card_fin, Fintype.card_coe]

end SFLean.Full.W.CYW001
