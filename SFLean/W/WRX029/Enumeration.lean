module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Nat.Find
public import Lean.Elab.Tactic.Omega

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.WRX029

def blockOffset (d : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, d i

theorem blockOffset_succ (d : ℕ → ℕ) (k : ℕ) :
    blockOffset d (k + 1) = blockOffset d k + d k := Finset.sum_range_succ _ _

theorem blockOffset_strictMono (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) :
    StrictMono (blockOffset d) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [blockOffset_succ]
  exact Nat.lt_add_of_pos_right (hd k)

def blockNumber (d : ℕ → ℕ) (i : Σ k, Fin (d k)) : ℕ := blockOffset d i.1 + i.2.val

theorem blockNumber_lt_of_first_lt (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)
    (i j : Σ k, Fin (d k)) (hij : i.1 < j.1) : blockNumber d i < blockNumber d j := by
  have h := (blockOffset_strictMono d hd).monotone (Nat.succ_le_of_lt hij)
  rw [blockOffset_succ] at h
  have hi := i.2.isLt
  dsimp [blockNumber]
  omega

theorem blockNumber_bijective (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) :
    Function.Bijective (blockNumber d) := by
  constructor
  · intro i j hij
    have hk : i.1 = j.1 := by
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact False.elim ((ne_of_lt (blockNumber_lt_of_first_lt d hd i j h)) hij)
      · exact h
      · exact False.elim ((ne_of_lt (blockNumber_lt_of_first_lt d hd j i h)) hij.symm)
    obtain ⟨k, i⟩ := i
    obtain ⟨l, j⟩ := j
    dsimp at hk
    subst l
    have hi : i = j := Fin.ext (Nat.add_left_cancel hij)
    subst j
    rfl
  · intro n
    have hex : ∃ k, n < blockOffset d (k + 1) :=
      ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) ((blockOffset_strictMono d hd).id_le _)⟩
    let k := Nat.find hex
    have hu : n < blockOffset d (k + 1) := Nat.find_spec hex
    have hl : blockOffset d k ≤ n := by
      by_cases hk : k = 0
      · simp [hk, blockOffset]
      · have h := Nat.find_min hex (show k - 1 < Nat.find hex by dsimp [k] at *; omega)
        have heq : k - 1 + 1 = k := by omega
        rw [heq] at h
        omega
    refine ⟨⟨k, ⟨n - blockOffset d k, ?_⟩⟩, ?_⟩
    · rw [blockOffset_succ] at hu
      omega
    · dsimp [blockNumber]
      omega

def blockEnumeration (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) : ℕ ≃ Σ k, Fin (d k) :=
  (Equiv.ofBijective (blockNumber d) (blockNumber_bijective d hd)).symm

theorem blockEnumeration_first_monotone (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) :
    Monotone (fun n => (blockEnumeration d hd n).1) := by
  intro n m hnm
  by_contra h
  have hlt := blockNumber_lt_of_first_lt d hd
    (blockEnumeration d hd m) (blockEnumeration d hd n) (Nat.lt_of_not_ge h)
  have hn : blockNumber d (blockEnumeration d hd n) = n :=
    (blockEnumeration d hd).symm_apply_apply n
  have hm : blockNumber d (blockEnumeration d hd m) = m :=
    (blockEnumeration d hd).symm_apply_apply m
  omega

end SFLean.Full.W.WRX029
