module

public import SFLean.Proofs.Surgery.A4_Basic

@[expose] public section

/-!
# Near and far rows for node A4
Source: Chapter 7, (N1)–(N4) and Lemma 7.9(1).
-/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery
variable {I J Cell Grp : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

lemma a4_encounter_cons_right (R : ℕ) (p q : List Cell) (x : Cell) :
    encounter G R p (x :: q) =
      (p.filter fun y => G.dist y x ≤ R).length + encounter G R p q := by
  induction p with
  | nil => simp [encounter]
  | cons y p ih =>
    simp only [encounter, List.flatMap_cons, List.filter_cons, List.length_append] at *
    split_ifs <;> simp_all <;> omega

lemma a4_encounter_comm (hG : GeomLaws G) (R : ℕ) (p q : List Cell) :
    encounter G R p q = encounter G R q p := by
  induction p with
  | nil => simp [encounter]
  | cons x p ih =>
    rw [a4_encounter_cons_right]
    simp only [encounter, List.flatMap_cons, List.length_append] at *
    rw [ih]
    congr 2
    apply List.filter_congr
    intro y _
    simp only [hG.2.1 x y]

lemma a4_near_cells_bound (R : ℕ) (p q : List Cell) :
    (p.toFinset.filter fun x => ∃ y ∈ q, G.dist x y ≤ R).card ≤ encounter G R p q := by
  induction p with
  | nil => simp [encounter]
  | cons x p ih =>
    simp only [List.toFinset_cons, Finset.filter_insert]
    by_cases hx : ∃ y ∈ q, G.dist x y ≤ R
    · rw [if_pos hx]
      have hp : 0 < (q.filter fun y => G.dist x y ≤ R).length := by
        obtain ⟨y, hy, hd⟩ := hx
        apply List.length_pos_iff.mpr
        intro he
        have hm : y ∈ q.filter (fun y => G.dist x y ≤ R) := by simp [hy, hd]
        simpa [he] using hm
      have hc := Finset.card_insert_le x
        (p.toFinset.filter fun x => ∃ y ∈ q, G.dist x y ≤ R)
      simp only [encounter, List.flatMap_cons, List.length_append] at *
      omega
    · rw [if_neg hx]
      simp only [encounter, List.flatMap_cons, List.length_append] at *
      omega

lemma a4_zero_encounter_far (R : ℕ) (p q : List Cell)
    (hz : encounter G R p q = 0) {x y : Cell} (hx : x ∈ p) (hy : y ∈ q) :
    R < G.dist x y := by
  by_contra h
  have hm : y ∈ p.flatMap (fun v => q.filter fun w => G.dist v w ≤ R) := by
    apply List.mem_flatMap.mpr
    exact ⟨x, hx, by simp [hy, Nat.le_of_not_gt h]⟩
  have he : p.flatMap (fun v => q.filter fun w => G.dist v w ≤ R) = [] :=
    List.length_eq_zero_iff.mp hz
  simpa [he] using hm

lemma a4_near_card (R : ℕ) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) :
    (nearRows D R u v).card ≤ JR R (some u.1.toRoute) (some v.1.toRoute) := by
  calc
    (nearRows D R u v).card ≤
        (u.1.toRoute.cells.toFinset.filter fun x =>
          ∃ y ∈ v.1.toRoute.cells, G.dist x y ≤ R).card := by
      apply Finset.card_le_card_of_injOn D.anch
      · intro i hi
        obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (a4_selected_anchor u.2 hi), hn⟩
      · exact (a4_anchor_injective u.2).mono (by intro i hi; exact (mem_filter.mp hi).1)
    _ ≤ _ := by simpa [JR] using a4_near_cells_bound (G := G) R u.1.toRoute.cells v.1.toRoute.cells

lemma a4_far_dist (R : ℕ) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b)
    {i k : I} (hi : i ∈ farRows D R u v) (hk : k ∈ v.selected) :
    R < G.dist (D.anch i) (D.anch k) := by
  obtain ⟨his, hin⟩ := mem_sdiff.mp hi
  have hn : ¬ ∃ x ∈ v.1.toRoute.cells, G.dist (D.anch i) x ≤ R := by
    intro h
    exact hin (mem_filter.mpr ⟨his, h⟩)
  exact Nat.lt_of_not_ge (fun h => hn ⟨D.anch k, a4_selected_anchor v.2 hk, h⟩)

lemma a4_shared_near (hG : GeomLaws G) (R : ℕ) {a b : Grp}
    (u : LabeledRoute G D a) (v : LabeledRoute G D b) :
    u.selected ∩ v.selected ⊆ nearRows D R u v := by
  intro i hi
  obtain ⟨hu, hv⟩ := mem_inter.mp hi
  exact mem_filter.mpr ⟨hu, D.anch i, a4_selected_anchor v.2 hv, by simp [hG.1]⟩

lemma a4_near_far_geometry : NearFarGeometryStatement G D := by
  intro hG R hR a b u v
  have hdis (a b : Grp) (u : LabeledRoute G D a) (v : LabeledRoute G D b) :
      Disjoint (farRows D R u v) v.selected := by
    apply Finset.disjoint_left.mpr
    intro i hi hv
    exact (mem_sdiff.mp hi).2 (a4_shared_near hG R u v (mem_inter.mpr ⟨(mem_sdiff.mp hi).1, hv⟩))
  refine ⟨?_, hdis a b u v, hdis b a v u, ?_, ?_, ?_⟩
  · intro i hi
    exact mem_inter.mpr ⟨a4_shared_near hG R u v hi,
      a4_shared_near hG R v u (by simpa [inter_comm] using hi)⟩
  · have h1 := a4_near_card R u v
    have h2 := a4_near_card R v u
    have he : JR R (some v.1.toRoute) (some u.1.toRoute) =
        JR R (some u.1.toRoute) (some v.1.toRoute) := by
      simpa [JR] using a4_encounter_comm hG R v.1.toRoute.cells u.1.toRoute.cells
    omega
  · intro i hi k hk
    exact a4_far_dist R u v hi hk
  · intro σ
    constructor
    · intro i hi
      have hf := a4_perm_inv_fixed v.2 (mem_sdiff.mp hi).2
      change σ (u.perm⁻¹ (v.perm⁻¹ i)) = σ (u.perm⁻¹ i)
      exact congrArg (fun k => σ (u.perm⁻¹ k)) hf
    · intro i hi
      have his := (mem_sdiff.mp hi).1
      have hn : v.perm⁻¹ i ∉ u.selected := by
        intro hk
        have hf := a4_inv_anchor_face v.2 his
        have hd := a4_far_dist R v u hi hk
        have hd1 := hG.2.2.2.1 _ _ hf
        change G.dist (D.anch (v.perm⁻¹ i)) (D.anch i) = 1 at hd1
        have he := hG.2.1 (D.anch (v.perm⁻¹ i)) (D.anch i)
        omega
      have hf := a4_perm_inv_fixed u.2 hn
      change σ (u.perm⁻¹ (v.perm⁻¹ i)) = σ (v.perm⁻¹ i)
      exact congrArg σ hf

end SFLean.Surgery
