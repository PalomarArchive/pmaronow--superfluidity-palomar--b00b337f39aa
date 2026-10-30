module

public import SFLean.Proofs.Surgery.B9_Routes

@[expose] public section

/-! Near/far partition and encounter-cardinality estimates. -/
noncomputable section
open Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp : Type*} [Fintype I] [DecidableEq I]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

/-- Adding one cell to the second occurrence list. -/
theorem b9_encounter_cons_right (G : CellGeom Cell) (R : ℕ) (p q : List Cell) (w : Cell) :
    encounter G R p (w::q) =
      (p.filter fun v => G.dist v w ≤ R).length + encounter G R p q := by
  induction p with
  | nil => simp [encounter]
  | cons v p ih =>
    by_cases hd : G.dist v w ≤ R <;>
      simp [encounter, hd] at ih ⊢ <;> omega

/-- Encounter counts are symmetric under the geometric distance laws. -/
theorem b9_encounter_symm (hG : GeomLaws G) (R : ℕ) (p q : List Cell) :
    encounter G R p q = encounter G R q p := by
  induction p with
  | nil => simp [encounter]
  | cons v p ih =>
    rw [b9_encounter_cons_right]
    simp only [encounter, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    congr 1
    simp_rw [hG.2.1 v]

/-- Each approached cell contributes at least one encounter occurrence. -/
theorem b9_approached_length_le (G : CellGeom Cell) (R : ℕ) (p q : List Cell) :
    (p.filter fun v => ∃ w ∈ q, G.dist v w ≤ R).length ≤ encounter G R p q := by
  induction p with
  | nil => simp [encounter]
  | cons v p ih =>
    by_cases hd : ∃ w ∈ q, G.dist v w ≤ R
    · obtain ⟨w,hw,hdw⟩ := hd
      have hp : 0 < (q.filter fun w => G.dist v w ≤ R).length := by
        apply List.length_pos_iff.mpr
        intro he
        have hm : w ∈ q.filter fun w => G.dist v w ≤ R := by simp [hw,hdw]
        simpa [he] using hm
      simp [encounter, show (∃ w ∈ q, G.dist v w ≤ R) from ⟨w,hw,hdw⟩] at ih ⊢
      omega
    · simp [encounter, hd] at ih ⊢
      omega

/-- The row-anchor list of a labeling is its route occurrence list. -/
theorem b9_rows_map_anchor {a : Grp} (u : LabeledRoute G D a) :
    u.2.rows.map D.anch = u.1.toRoute.cells := by
  simp only [Labeling.rows, List.map_ofFn]
  have he : (fun k => D.anch (u.2 k).1) = fun k : Fin u.1.toRoute.cells.length => u.1.toRoute.cells[k] := by
    funext k; exact (u.2 k).2.1
  change List.ofFn (fun k : Fin u.1.toRoute.cells.length => D.anch (u.2 k).1) = _
  rw [he]
  exact List.ofFn_getElem

/-- The number of near rows on either route is bounded by its encounter count. -/
theorem b9_near_card_le {a b : Grp} (u : LabeledRoute G D a)
    (v : LabeledRoute G D b) (R : ℕ) :
    (nearRows D R u v).card ≤ JR R (some u.1.toRoute) (some v.1.toRoute) := by
  have he : (nearRows D R u v).card =
      (u.1.toRoute.cells.filter fun x => ∃ w ∈ v.1.toRoute.cells, G.dist x w ≤ R).length := by
    unfold nearRows LabeledRoute.selected Labeling.selected
    rw [List.filter_toFinset, List.toFinset_card_of_nodup ((b9_rows_nodup u).filter _)]
    rw [← b9_rows_map_anchor u, List.filter_map, List.length_map]
    rfl
  rw [he]
  simpa [JR] using b9_approached_length_le G R u.1.toRoute.cells v.1.toRoute.cells

/-- The two near row counts have the printed total bound. -/
theorem b9_near_card_sum (hG : GeomLaws G) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (R : ℕ) :
    (nearRows D R u v).card + (nearRows D R v u).card ≤
      2 * JR R (some u.1.toRoute) (some v.1.toRoute) := by
  have hu := b9_near_card_le u v R
  have hv := b9_near_card_le v u R
  have he : JR R (some v.1.toRoute) (some u.1.toRoute) =
      JR R (some u.1.toRoute) (some v.1.toRoute) := by
    simpa [JR] using b9_encounter_symm hG R v.1.toRoute.cells u.1.toRoute.cells
  rw [he] at hv
  omega

/-- The near union restricted to the first route is exactly its near set. -/
theorem b9_near_union_inter (hG : GeomLaws G) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (R : ℕ) :
    (nearRows D R u v ∪ nearRows D R v u) ∩ u.selected = nearRows D R u v := by
  ext i
  simp only [mem_inter]
  constructor
  · rintro ⟨hi,hs⟩
    rcases mem_union.mp hi with h | h
    · exact h
    · exact b9_shared_near hG u v R (mem_inter.mpr ⟨hs,(mem_filter.mp h).1⟩)
  · intro h
    exact ⟨mem_union_left _ h,(mem_filter.mp h).1⟩

/-- The near and far unions form a disjoint partition of the row union. -/
theorem b9_near_far_partition (hG : GeomLaws G) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) (R : ℕ) :
    (farRows D R u v ∪ farRows D R v u) ∪ (nearRows D R u v ∪ nearRows D R v u) =
      u.selected ∪ v.selected ∧
    Disjoint (farRows D R u v ∪ farRows D R v u) (nearRows D R u v ∪ nearRows D R v u) ∧
    Disjoint (farRows D R u v) (farRows D R v u) := by
  have hc : nearRows D R u v ⊆ u.selected := filter_subset _ _
  have hc' : nearRows D R v u ⊆ v.selected := filter_subset _ _
  have hf := b9_far_disjoint hG u v R
  have hf' := b9_far_disjoint hG v u R
  constructor
  · ext i
    simp only [farRows, mem_union, mem_sdiff]
    have hci : i ∈ nearRows D R u v → i ∈ u.selected := fun h => hc h
    have hci' : i ∈ nearRows D R v u → i ∈ v.selected := fun h => hc' h
    tauto
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hk
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hk with hk | hk
    · exact (mem_sdiff.mp hi).2 hk
    · exact (Finset.disjoint_left.mp hf hi) (hc' hk)
    · exact (Finset.disjoint_left.mp hf' hi) (hc hk)
    · exact (mem_sdiff.mp hi).2 hk
  · exact hf.mono_right (sdiff_subset : farRows D R v u ⊆ v.selected)

end SFLean.Surgery
