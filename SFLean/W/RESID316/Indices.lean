module

public import SFLean.Full.Contrib.RESID01.Occupation
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.List.OfFn

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.RESID316

def tupleOccupation {α : Type*} {j : ℕ} (m : Fin j → α) :
    {n : α →₀ ℕ // n.sum (fun _ k => k) = j} := by
  classical
  refine ⟨(List.ofFn m : Multiset α).toFinsupp, ?_⟩
  change (List.ofFn m : Multiset α).toFinsupp.sum (fun _ => id) = j
  rw [Multiset.toFinsupp_sum_eq]
  simp

theorem tupleOccupation_surjective (α : Type*) (j : ℕ) :
    Function.Surjective (@tupleOccupation α j) := by
  classical
  intro n
  obtain ⟨l, hl⟩ := Quotient.exists_rep n.val.toMultiset
  have hj : l.length = j := by
    have hc := congrArg Multiset.card hl
    have hn : n.val.sum (fun _ => id) = j := n.property
    simpa only [Multiset.quot_mk_to_coe, Multiset.coe_card,
      Finsupp.card_toMultiset, hn] using hc
  subst j
  refine ⟨l.get, ?_⟩
  apply Subtype.ext
  change (List.ofFn l.get : Multiset α).toFinsupp = n.val
  rw [List.ofFn_get]
  rw [show (l : Multiset α) = n.val.toMultiset from hl]
  exact Finsupp.toMultiset_toFinsupp _

theorem tupleOccupation_support {α : Type*} {j : ℕ} (m : Fin j → α) (i : Fin j) :
    m i ∈ (tupleOccupation m).val.support := by
  classical
  change m i ∈ (List.ofFn m : Multiset α).toFinsupp.support
  rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_coe]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem tupleOccupation_finite_fiber {α : Type*} {j : ℕ}
    (n : {n : α →₀ ℕ // n.sum (fun _ k => k) = j}) :
    {m : Fin j → α | tupleOccupation m = n}.Finite := by
  classical
  apply (Set.Finite.pi (fun _ : Fin j => n.val.support.finite_toSet)).subset
  intro m hm i _
  have h := tupleOccupation_support m i
  rwa [hm] at h

theorem tupleOccupation_eq_sum {α : Type*} {j : ℕ} (m : Fin j → α) :
    (tupleOccupation m).val = ∑ i, Finsupp.single (m i) 1 := by
  classical
  induction j with
  | zero => simp [tupleOccupation]
  | succ j ih =>
    simp only [tupleOccupation, List.ofFn_succ, ← Multiset.cons_coe,
      show ∀ x (s : Multiset α), x ::ₘ s = {x} + s from fun _ _ => rfl,
      map_add, Multiset.toFinsupp_singleton, Fin.sum_univ_succ]
    exact congrArg (fun z => Finsupp.single (m 0) 1 + z) (ih (Fin.tail m))

theorem tupleOccupation_energy {α : Type*} {j : ℕ} (E : α → ℝ) (m : Fin j → α) :
    (tupleOccupation m).val.sum (fun k d => (d : ℝ) * E k) = ∑ i, E (m i) := by
  classical
  rw [tupleOccupation_eq_sum, ← Finsupp.sum_finsetSum_index]
  · simp
  · intro k
    simp
  · intro k d e
    push_cast
    ring

theorem tupleOccupation_eq_exists_perm {α : Type*} {j : ℕ} (m l : Fin j → α)
    (h : tupleOccupation m = tupleOccupation l) :
    ∃ π : Equiv.Perm (Fin j), m ∘ π = l := by
  classical
  have hcount (w : Fin j → α) (k : α) :
      Fintype.card {i : Fin j // w i = k} = (tupleOccupation w).val k := by
    rw [tupleOccupation_eq_sum]
    simp [Finsupp.coe_finsetSum, Finsupp.single_apply, Fintype.card_subtype, eq_comm]
  have heq (k : α) : Fintype.card {i : Fin j // l i = k} =
      Fintype.card {i : Fin j // m i = k} := by
    rw [hcount, hcount, h]
  let e (k : α) : {i : Fin j // l i = k} ≃ {i : Fin j // m i = k} :=
    Fintype.equivOfCardEq (heq k)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

end SFLean.Full.W.RESID316
