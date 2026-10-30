module

public import SFLean.Full.Area.PartitionNodes
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section
open Set

namespace SFLean.Full.W.ARW031
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem validPartition_pos {n : ℕ} {p : Fin (n+1) → Time}
    (hp : validPartition p) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst n
  have h : zeroTime = oneTime := hp.1.symm.trans hp.2.1
  have := congrArg Subtype.val h
  norm_num [zeroTime, oneTime] at this

theorem refined_interval_contained {n r : ℕ}
    {p : Fin (n+1) → Time} {s : Fin (r+1) → Time}
    (hp : validPartition p) (hs : validPartition s) (href : refines p s) (i : Fin r) :
    ∃ k : Fin n, p k.castSucc ≤ s i.castSucc ∧ s i.succ ≤ p k.succ := by
  classical
  let J := Finset.univ.filter (fun j : Fin (n+1) => p j ≤ s i.castSucc)
  have hJ : J.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hp.1]
    exact (s i.castSucc).property.1
  let j := J.max' hJ
  have hj : p j ≤ s i.castSucc := (Finset.mem_filter.mp (J.max'_mem hJ)).2
  have hlt : s i.castSucc < oneTime := by
    rw [← hs.2.1]
    apply hs.2.2
    exact Fin.castSucc_lt_last i
  have hjn : j.val < n := by
    have hne : j ≠ Fin.last n := by
      intro heq
      rw [heq, hp.2.1] at hj
      exact (not_le_of_gt hlt) hj
    have hle := j.isLt
    have hval : j.val ≠ n := fun heq => hne (Fin.ext heq)
    omega
  let k : Fin n := ⟨j.val, hjn⟩
  have hcast : k.castSucc = j := Fin.ext rfl
  refine ⟨k, by simpa only [hcast] using hj, ?_⟩
  have hnext : s i.castSucc < p k.succ := by
    by_contra h
    have hmem : k.succ ∈ J := by
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_of_not_gt h
    have hle : k.succ ≤ j := J.le_max' _ hmem
    have := Fin.le_iff_val_le_val.mp hle
    change j.val + 1 ≤ j.val at this
    omega
  obtain ⟨l, hl⟩ := href ⟨k.succ, rfl⟩
  have hil : i.castSucc < l := hs.2.2.lt_iff_lt.mp (by simpa only [hl] using hnext)
  have his : i.succ ≤ l := by
    apply Fin.le_iff_val_le_val.mpr
    have := Fin.lt_def.mp hil
    change i.val + 1 ≤ l.val
    change i.val < l.val at this
    omega
  rw [← hl]
  exact hs.2.2.monotone his

theorem partitionMesh_le_of_refines {n r : ℕ}
    {p : Fin (n+1) → Time} {s : Fin (r+1) → Time}
    (hp : validPartition p) (hs : validPartition s) (href : refines p s) :
    partitionMesh s ≤ partitionMesh p := by
  have hr := validPartition_pos hs
  have hne : (Set.range (fun k : Fin r =>
      (s k.succ).val - (s k.castSucc).val)).Nonempty :=
    ⟨_, ⟨⟨0, hr⟩, rfl⟩⟩
  apply csSup_le hne
  rintro z ⟨i, rfl⟩
  obtain ⟨k, hk₁, hk₂⟩ := refined_interval_contained hp hs href i
  have hgap : (p k.succ).val - (p k.castSucc).val ≤ partitionMesh p :=
    le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩
  have h₁ : (p k.castSucc).val ≤ (s i.castSucc).val := hk₁
  have h₂ : (s i.succ).val ≤ (p k.succ).val := hk₂
  exact le_trans (sub_le_sub h₂ h₁) hgap

theorem PartitionMergeStatement_holds : SFLean.Full.Area.PartitionMergeStatement := by
  classical
  intro n m p q hp hq
  let U : Finset Time := Finset.univ.image p ∪ Finset.univ.image q
  have hpU : Set.range p ⊆ (U : Set Time) := by
    rintro z ⟨i, rfl⟩
    simp only [U, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact Or.inl ⟨i, rfl⟩
  have hqU : Set.range q ⊆ (U : Set Time) := by
    rintro z ⟨i, rfl⟩
    simp only [U, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact Or.inr ⟨i, rfl⟩
  have hU : U.Nonempty := ⟨p 0, hpU ⟨0, rfl⟩⟩
  have hcard : U.card = (U.card-1)+1 := by
    have := Finset.card_pos.mpr hU
    omega
  let s : Fin (U.card-1+1) → Time := U.orderEmbOfFin hcard
  have hsmono : StrictMono s := (U.orderEmbOfFin hcard).strictMono
  have hsrange : Set.range s = (U : Set Time) := Finset.range_orderEmbOfFin U hcard
  have hrefp : refines p s := by
    unfold refines
    rw [hsrange]
    exact hpU
  have hrefq : refines q s := by
    unfold refines
    rw [hsrange]
    exact hqU
  have hs0 : s 0 = zeroTime := by
    obtain ⟨i, hi⟩ := hrefp ⟨0, rfl⟩
    apply le_antisymm
    · rw [← hp.1, ← hi]
      exact hsmono.monotone (Fin.zero_le i)
    · exact (s 0).property.1
  have hs1 : s (Fin.last (U.card-1)) = oneTime := by
    obtain ⟨i, hi⟩ := hrefp ⟨Fin.last n, rfl⟩
    apply le_antisymm
    · exact (s (Fin.last (U.card-1))).property.2
    · rw [← hp.2.1, ← hi]
      exact hsmono.monotone (Fin.le_last i)
  have hs : validPartition s := ⟨hs0, hs1, hsmono⟩
  exact ⟨U.card-1, s, hs, hrefp, hrefq,
    le_min (partitionMesh_le_of_refines hp hs hrefp)
      (partitionMesh_le_of_refines hq hs hrefq)⟩

end SFLean.Full.W.ARW031
