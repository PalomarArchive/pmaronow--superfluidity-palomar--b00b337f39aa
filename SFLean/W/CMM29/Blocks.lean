module

public import SFLean.W.AMM29.Finite
public import SFLean.Full.Contrib.CMM.TraceLeaves

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators ENNReal
namespace SFLean.Full.W.CMM29
open SFLean.Full.Contrib.CMM
open SFLean.Full.W.AMM29 (occupationVector colorCount)

def blockStart (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (n : Fin (a.nstar+1)) : ℕ :=
  a.q.N-occupationTotal a o + ∑ m ∈ Finset.univ.filter (· < n), (o m).val

def blockEnd (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (n : Fin (a.nstar+1)) : ℕ :=
  a.q.N-occupationTotal a o + ∑ m ∈ Finset.univ.filter (· ≤ n), (o m).val

theorem block_length (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (n : Fin (a.nstar+1)) : blockEnd a o n = blockStart a o n + (o n).val := by
  have hs : Finset.univ.filter (· ≤ n) = insert n (Finset.univ.filter (· < n)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  simp [blockEnd, blockStart, hs, Finset.sum_insert, add_comm, add_left_comm]

theorem block_order (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    {m n : Fin (a.nstar+1)} (hmn : m < n) : blockEnd a o m ≤ blockStart a o n := by
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans_lt hmn

theorem block_unique (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (i : ℕ) {m n : Fin (a.nstar+1)}
    (hm : blockStart a o m ≤ i ∧ i < blockEnd a o m)
    (hn : blockStart a o n ≤ i ∧ i < blockEnd a o n) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · have := block_order a o h
    omega
  · exact h
  · have := block_order a o h
    omega

theorem occupationAssignment_some (a : Application)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (i : Fin a.q.N) (n : Fin (a.nstar+1)) :
    occupationAssignment a o i = some n ↔
      blockStart a o n ≤ i.val ∧ i.val < blockEnd a o n := by
  unfold occupationAssignment
  split_ifs with h
  · have hh : blockStart a o (Classical.choose h) ≤ i.val ∧
        i.val < blockEnd a o (Classical.choose h) := Classical.choose_spec h
    constructor
    · intro heq
      exact Option.some.inj heq ▸ hh
    · intro hn
      exact congrArg some (block_unique a o i.val hh hn)
  · constructor
    · exact False.elim
    · intro hn
      exact False.elim (h ⟨n, hn⟩)

theorem block_end_le (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (n : Fin (a.nstar+1)) : blockEnd a o n ≤ a.q.N := by
  have hs : (∑ m ∈ Finset.univ.filter (· ≤ n), (o m).val) ≤ occupationTotal a o :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  dsimp [blockEnd]
  omega

def blockFiberEquiv (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (n : Fin (a.nstar+1)) :
    {i // occupationAssignment a o i = some n} ≃ Fin (o n).val where
  toFun i := ⟨i.val.val - blockStart a o n, by
    have hi := (occupationAssignment_some a o i.val n).mp i.property
    have hl := block_length a o n
    omega⟩
  invFun j := ⟨⟨blockStart a o n + j.val, by
    have hl := block_length a o n
    have hb := block_end_le a o ho n
    omega⟩, (occupationAssignment_some a o _ n).mpr (by
      change blockStart a o n ≤ blockStart a o n + j.val ∧
        blockStart a o n + j.val < blockEnd a o n
      have hl := block_length a o n
      constructor <;> omega)⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hi := (occupationAssignment_some a o i.val n).mp i.property
    dsimp
    omega
  right_inv j := by
    apply Fin.ext
    dsimp
    omega

theorem occupationVector_assignment (a : Application)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (ho : occupationTotal a o ≤ a.q.N) :
    occupationVector (occupationAssignment a o) = o := by
  funext n
  apply Fin.ext
  simpa only [occupationVector, colorCount, Fintype.card_eq_nat_card, Nat.card_fin] using
    Nat.card_congr (blockFiberEquiv a o ho n)

end SFLean.Full.W.CMM29
