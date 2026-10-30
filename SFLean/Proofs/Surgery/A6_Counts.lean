module

public import SFLean.Proofs.Surgery.A6_Routes
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Encounter budgets for the changed-row denominator telescope. -/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery.A6
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}
variable {γ γ' : Route G}

def neighbors (G : CellGeom Cell) (R : ℕ) (γ : Route G) (v : Cell) : ℕ :=
  #{k : Fin γ.cells.length | G.dist v γ.cells[k] ≤ R}

theorem neighbors_pos {R : ℕ} {v : Cell} (k : Fin γ.cells.length)
    (hk : G.dist v γ.cells[k] ≤ R) : 0 < neighbors G R γ v := by
  exact card_pos.2 ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩⟩

theorem filter_length (l : List Cell) (f : Cell → Bool) :
    (l.filter f).length = ∑ k : Fin l.length, if f l[k] then 1 else 0 := by
  change (l.filter f).length = ∑ k : Fin l.length, if f l[k.val] then 1 else 0
  rw [← List.sum_ofFn]
  rw [List.ofFn_getElem_eq_map l (fun x => if f x then (1 : ℕ) else 0)]
  induction l with
  | nil => simp
  | cons v l ih => cases h : f v <;> simp_all [Nat.add_comm]

theorem encounter_sum (G : CellGeom Cell) (R : ℕ) (l l' : List Cell) :
    encounter G R l l' =
      ∑ k : Fin l.length, ∑ j : Fin l'.length,
        if G.dist l[k] l'[j] ≤ R then 1 else 0 := by
  unfold encounter
  rw [List.length_flatMap]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  apply sum_congr rfl
  intro k hk
  simpa using filter_length l' (fun w => decide (G.dist l[k.val] w ≤ R))

theorem sum_neighbors (R : ℕ) (γ γ' : Route G) :
    (∑ k : Fin γ.cells.length, neighbors G R γ' γ.cells[k]) =
      JR R (some γ) (some γ') := by
  simp only [JR, Option.toList_some, List.flatMap_singleton, List.flatMap_nil,
    List.append_nil]
  rw [encounter_sum]
  apply sum_congr rfl
  intro k hk
  simp [neighbors, sum_ite]

theorem sum_neighbors_reverse (hG : GeomLaws G) (R : ℕ) (γ γ' : Route G) :
    (∑ k : Fin γ'.cells.length, neighbors G R γ γ'.cells[k]) =
      JR R (some γ) (some γ') := by
  rw [sum_neighbors]
  simp only [JR, Option.toList_some, List.flatMap_singleton, List.flatMap_nil,
    List.append_nil]
  rw [encounter_sum, encounter_sum, sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro j hj
  rw [hG.2.1]

theorem count_le_add_changes (σ τ : I ≃ J) (v : Cell) :
    count D a σ v ≤ count D a τ v + #{i | D.anch i = v ∧ σ i ≠ τ i} := by
  let s : Finset I := {i | D.anch i = v ∧ D.grp i = a ∧ D.A i (σ i) = true}
  let t : Finset I := {i | D.anch i = v ∧ D.grp i = a ∧ D.A i (τ i) = true}
  let c : Finset I := {i | D.anch i = v ∧ σ i ≠ τ i}
  have hs : s ⊆ t ∪ c := by
    intro i hi
    have hi' : D.anch i = v ∧ D.grp i = a ∧ D.A i (σ i) = true := by
      simpa [s] using hi
    by_cases he : σ i = τ i
    · exact mem_union_left _ (by simp [t, ← he, hi'])
    · exact mem_union_right _ (by simp [c, hi'.1, he])
  exact (card_le_card hs).trans (card_union_le t c)

theorem count_eq_of_fixed (σ τ : I ≃ J) (v : Cell)
    (h : ∀ i, D.anch i = v → σ i = τ i) : count D a σ v = count D a τ v := by
  unfold count
  congr 1
  ext i
  by_cases hi : D.anch i = v
  · simp [hi, h i hi]
  · simp [hi]

theorem changed_one (ℓ : Labeling D γ a) (σ : I ≃ J) (v : Cell) :
    #{i | D.anch i = v ∧ σ i ≠ ract σ ℓ.perm i} ≤ 1 := by
  apply card_le_one.2
  intro i hi j hj
  simp only [mem_filter, mem_univ, true_and] at hi hj
  have hm : ∀ i, σ i ≠ ract σ ℓ.perm i → i ∈ ℓ.selected := by
    intro i h
    by_contra hn
    exact h (by simp [ract, perm_fixed ℓ hn])
  exact anchor_injective ℓ (hm i hi.2) (hm j hj.2) (hi.1.trans hj.1.symm)

theorem first_count_bound (hG : GeomLaws G) (R : ℕ) (ℓ : Labeling D γ' a)
    (σ : I ≃ J) (v : Cell) :
    count D a σ v ≤ count D a (ract σ ℓ.perm) v + neighbors G R γ' v := by
  by_cases hn : neighbors G R γ' v = 0
  · have heq : count D a σ v = count D a (ract σ ℓ.perm) v := by
      apply count_eq_of_fixed
      intro i hi
      have hnot : i ∉ ℓ.selected := by
        intro hm
        obtain ⟨k, rfl⟩ := (mem_selected ℓ i).1 hm
        have hd : G.dist v γ'.cells[k] ≤ R := by rw [← (ℓ k).2.1, hi, hG.1]; omega
        have := neighbors_pos k hd
        omega
      simp [ract, perm_fixed ℓ hnot]
    omega
  · have h := count_le_add_changes (D := D) (a := a) σ (ract σ ℓ.perm) v
    have hc := changed_one ℓ σ v
    omega

theorem perm_anchor_near (hG : GeomLaws G) (ℓ : Labeling D γ a) (i : I) :
    G.dist (D.anch (ℓ.perm i)) (D.anch i) ≤ 1 := by
  by_cases hi : i ∈ ℓ.selected
  · obtain ⟨k, rfl⟩ := (mem_selected ℓ i).1 hi
    rw [perm_apply, (ℓ _).2.1, (ℓ k).2.1, hG.2.1]
    exact le_of_eq (hG.2.2.2.1 _ _ (γ.adj k k.isLt))
  · rw [perm_fixed ℓ hi, hG.1]
    omega

theorem conjugate_fixed (hG : GeomLaws G) {R : ℕ} (hR : 1 ≤ R)
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a)
    (hs : (conjugate ℓ.perm ℓ'.perm).support = ℓ.selected.image ℓ'.perm)
    (v : Cell) (hn : neighbors G R γ v = 0) (i : I) (hi : D.anch i = v) :
    conjugate ℓ.perm ℓ'.perm i = i := by
  by_contra he
  have hm : i ∈ (conjugate ℓ.perm ℓ'.perm).support := by simpa using he
  rw [hs] at hm
  obtain ⟨j, hj, hji⟩ := mem_image.1 hm
  obtain ⟨k, rfl⟩ := (mem_selected ℓ j).1 hj
  have hd := perm_anchor_near hG ℓ' (ℓ k).1
  rw [hji, hi, (ℓ k).2.1] at hd
  have := neighbors_pos k (hd.trans hR)
  omega

theorem second_count_bound (hG : GeomLaws G) {R : ℕ} (hR : 1 ≤ R)
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) (σ : I ≃ J)
    (hs : (conjugate ℓ.perm ℓ'.perm).support = ℓ.selected.image ℓ'.perm)
    (hc : ∀ v, #{i | D.anch i = v ∧ ract σ (conjugate ℓ.perm ℓ'.perm) i ≠ σ i} ≤ 2)
    (v : Cell) : count D a σ v ≤ count D a (ract σ (conjugate ℓ.perm ℓ'.perm)) v +
      2 * neighbors G R γ v := by
  by_cases hn : neighbors G R γ v = 0
  · have heq : count D a σ v = count D a (ract σ (conjugate ℓ.perm ℓ'.perm)) v := by
      apply count_eq_of_fixed
      intro i hi
      simp [ract, conjugate_fixed hG hR ℓ ℓ' hs v hn i hi]
    omega
  · have h := count_le_add_changes (D := D) (a := a) σ
      (ract σ (conjugate ℓ.perm ℓ'.perm)) v
    have hc' : #{i | D.anch i = v ∧ σ i ≠ ract σ (conjugate ℓ.perm ℓ'.perm) i} ≤ 2 := by
      simpa only [ne_comm] using hc v
    omega

end SFLean.Surgery.A6
