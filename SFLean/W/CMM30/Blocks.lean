module

public import SFLean.Full.Contrib.CMM.TraceLeaves

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM30
open SFLean.Full.Contrib.CMM

abbrev blockSize (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (c : Option (Fin (a.nstar+1))) : ℕ :=
  match c with
  | none => a.q.N - occupationTotal a o
  | some n => (o n).val

def blockOffset (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (n : Fin (a.nstar+1)) : ℕ :=
  ∑ m ∈ Finset.univ.filter (· < n), (o m).val

theorem blockOffset_add (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (n : Fin (a.nstar+1)) :
    blockOffset a o n + (o n).val = ∑ m ∈ Finset.univ.filter (· ≤ n), (o m).val := by
  have he : Finset.univ.filter (· ≤ n) = insert n (Finset.univ.filter (· < n)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [he, Finset.sum_insert]
  · exact Nat.add_comm _ _
  · simp

theorem blockOffset_bound (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (n : Fin (a.nstar+1)) :
    blockOffset a o n + (o n).val ≤ occupationTotal a o := by
  rw [blockOffset_add]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem blockOffset_order (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    {m n : Fin (a.nstar+1)} (hmn : m < n) :
    blockOffset a o m + (o m).val ≤ blockOffset a o n := by
  rw [blockOffset_add]
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_le_of_lt hi hmn

def blockIndex (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N)
    (p : (c : Option (Fin (a.nstar+1))) × Fin (blockSize a o c)) : Fin a.q.N :=
  match p with
  | ⟨none, j⟩ => ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩
  | ⟨some n, j⟩ => ⟨a.q.N - occupationTotal a o + blockOffset a o n + j.val, by
      have hb := blockOffset_bound a o n
      have hj := j.isLt
      dsimp only [blockSize] at hj
      omega⟩

theorem blockIndex_injective (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) : Function.Injective (blockIndex a o ho) := by
  rintro ⟨c, i⟩ ⟨d, j⟩ he
  have hv := congrArg Fin.val he
  cases c with
  | none =>
    cases d with
    | none =>
      have hij : i = j := Fin.ext hv
      subst j
      rfl
    | some n =>
      have hi := i.isLt
      change i.val = a.q.N - occupationTotal a o + blockOffset a o n + j.val at hv
      dsimp only [blockSize] at hi
      omega
  | some m =>
    cases d with
    | none =>
      have hj := j.isLt
      change a.q.N - occupationTotal a o + blockOffset a o m + i.val = j.val at hv
      dsimp only [blockSize] at hj
      omega
    | some n =>
      change a.q.N - occupationTotal a o + blockOffset a o m + i.val =
        a.q.N - occupationTotal a o + blockOffset a o n + j.val at hv
      have hi := i.isLt
      have hj := j.isLt
      dsimp only [blockSize] at hi hj
      have hmn : m = n := by
        rcases lt_trichotomy m n with h | h | h
        · have hb := blockOffset_order a o h
          omega
        · exact h
        · have hb := blockOffset_order a o h
          omega
      subst n
      have hij : i = j := Fin.ext (by omega)
      subst j
      rfl

theorem blockSize_sum (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) : ∑ c, blockSize a o c = a.q.N := by
  simp only [Fintype.sum_option, blockSize]
  exact Nat.sub_add_cancel ho

def blockEquiv (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) :
    ((c : Option (Fin (a.nstar+1))) × Fin (blockSize a o c)) ≃ Fin a.q.N :=
  Equiv.ofBijective (blockIndex a o ho)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨blockIndex_injective a o ho, by simp [Fintype.card_sigma, blockSize_sum a o ho]⟩)

theorem blockIndex_color (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N)
    (c : Option (Fin (a.nstar+1))) (j : Fin (blockSize a o c)) :
    occupationAssignment a o (blockEquiv a o ho ⟨c,j⟩) = c := by
  cases c with
  | none =>
    have hj := j.isLt
    dsimp only [blockSize] at hj
    unfold occupationAssignment
    split_ifs with h
    · obtain ⟨n, hn, _⟩ := h
      change a.q.N - occupationTotal a o + blockOffset a o n ≤ j.val at hn
      omega
    · rfl
  | some n =>
    have hj := j.isLt
    dsimp only [blockSize] at hj
    have hn : a.q.N - occupationTotal a o + blockOffset a o n ≤
        (blockEquiv a o ho ⟨some n,j⟩).val ∧
        (blockEquiv a o ho ⟨some n,j⟩).val <
        a.q.N - occupationTotal a o +
          ∑ m ∈ Finset.univ.filter (· ≤ n), (o m).val := by
      change a.q.N - occupationTotal a o + blockOffset a o n ≤
        a.q.N - occupationTotal a o + blockOffset a o n + j.val ∧ _
      rw [← blockOffset_add]
      change _ ∧ a.q.N - occupationTotal a o + blockOffset a o n + j.val < _
      omega
    unfold occupationAssignment
    split_ifs with h
    · have hc := Classical.choose_spec h
      have he : Classical.choose h = n := by
        rcases lt_trichotomy (Classical.choose h) n with hlt | heq | hlt
        · have hb := blockOffset_order a o hlt
          have hu := hc.2
          rw [← blockOffset_add] at hu
          change a.q.N - occupationTotal a o + blockOffset a o n + j.val < _ at hu
          omega
        · exact heq
        · have hb := blockOffset_order a o hlt
          have hl := hc.1
          change a.q.N - occupationTotal a o + blockOffset a o (Classical.choose h) ≤
            a.q.N - occupationTotal a o + blockOffset a o n + j.val at hl
          omega
      exact congrArg some he
    · exact (h ⟨n, hn⟩).elim

end SFLean.Full.W.CMM30
