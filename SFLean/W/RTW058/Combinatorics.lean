module

public import SFLean.Full.Routes.ProbabilityNodes
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Max

@[expose] public section

open scoped BigOperators Classical

namespace SFLean.Full.W.RTW058

lemma sup_mem (S : Finset ℕ) (hS : S.Nonempty) : S.sup id ∈ S := by
  simpa using S.sup_mem_of_nonempty (f := id) hS

lemma notMem_of_sup_lt {S : Finset ℕ} {v : ℕ} (hv : S.sup id < v) : v ∉ S := by
  intro h
  exact (not_lt_of_ge (Finset.le_sup (f := id) h)) hv

lemma sup_insert_of_lt {S : Finset ℕ} {v : ℕ} (hv : S.sup id < v) :
    (insert v S).sup id = v := by
  simp [Finset.sup_insert, max_eq_left hv.le]

lemma sup_erase_lt (S : Finset ℕ) (hS : 2 ≤ S.card) :
    (S.erase (S.sup id)).sup id < S.sup id := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hmem := sup_mem S hne
  have hcard : (S.erase (S.sup id)).card = S.card - 1 := Finset.card_erase_of_mem hmem
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (S.erase (S.sup id)).card by omega)
  have hlt : ∀ a ∈ S.erase (S.sup id), a < S.sup id := by
    intro a ha
    exact lt_of_le_of_ne (Finset.le_sup (f := id) (Finset.mem_of_mem_erase ha))
      (Finset.ne_of_mem_erase ha)
  exact (Finset.sup_lt_iff (show 0 < S.sup id from lt_of_le_of_lt (Nat.zero_le u) (hlt u hu))).mpr hlt

lemma ordered_sum_succ (n r : ℕ) (hr : 1 ≤ r) (x : ℕ → ℝ) :
    (∑ T ∈ (Finset.range (n+1)).powersetCard (r+1), ∏ u ∈ T, x u) =
      ∑ S ∈ (Finset.range (n+1)).powersetCard r,
        (∏ u ∈ S, x u) * ∑ v ∈ Finset.Ioc (S.sup id) n, x v := by
  classical
  symm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => insert p.2 p.1) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hS, hv⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hv
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.insert_subset (Finset.mem_range.mpr (by omega)) hsub,
      by rw [Finset.card_insert_of_notMem (notMem_of_sup_lt hlo), hcard]⟩
  · intro p hp q hq he
    have hpv := (Finset.mem_Ioc.mp (Finset.mem_sigma.mp hp).2).1
    have hqv := (Finset.mem_Ioc.mp (Finset.mem_sigma.mp hq).2).1
    have hv : p.2 = q.2 := by
      have := congrArg (fun S : Finset ℕ => S.sup id) he
      simpa [sup_insert_of_lt hpv, sup_insert_of_lt hqv] using this
    have hS : p.1 = q.1 := by
      have := congrArg (fun S : Finset ℕ => S.erase p.2) he
      have hpn : q.2 ∉ p.1 := by simpa only [hv] using notMem_of_sup_lt hpv
      simpa only [hv, Finset.erase_insert hpn,
        Finset.erase_insert (notMem_of_sup_lt hqv)] using this
    exact Sigma.ext hS (by simpa using hv)
  · intro T hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hmem := sup_mem T hne
    refine ⟨⟨T.erase (T.sup id), T.sup id⟩, ?_, Finset.insert_erase hmem⟩
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.Subset.trans (Finset.erase_subset _ _) hsub,
        by rw [Finset.card_erase_of_mem hmem, hcard]; omega⟩
    · apply Finset.mem_Ioc.mpr
      exact ⟨sup_erase_lt T (by omega), Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub hmem))⟩
  · intro p hp
    have hv := (Finset.mem_Ioc.mp (Finset.mem_sigma.mp hp).2).1
    rw [Finset.prod_insert (notMem_of_sup_lt hv), mul_comm]

end SFLean.Full.W.RTW058
