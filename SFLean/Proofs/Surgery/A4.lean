module

public import SFLean.Proofs.Surgery.A4_Geometry

@[expose] public section

/-!
# Node A4: separated surgery routes and distinct groups
Source: Chapter 7, (N1)–(N4), Lemma 7.9(1),(2), and Lemma 7.13(1).
The route-indexing contract is the only node dependency.
-/
noncomputable section
open Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp}

lemma a4_cells_disjoint (hG : GeomLaws G) (R : ℕ) {γ δ : Route G}
    (hz : JR R (some γ) (some δ) = 0) :
    Disjoint γ.cells.toFinset δ.cells.toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hd := a4_zero_encounter_far R γ.cells δ.cells (by simpa [JR] using hz)
    (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  rw [hG.1] at hd
  omega

lemma a4_separated_rows {a b : Grp} {γ δ : Route G}
    (ℓ : Labeling D γ a) (m : Labeling D δ b)
    (h : Disjoint γ.cells.toFinset δ.cells.toFinset) : Disjoint ℓ.selected m.selected := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp h
    (List.mem_toFinset.mpr (a4_selected_anchor ℓ hi))
    (List.mem_toFinset.mpr (a4_selected_anchor m hj))

lemma a4_separated_rate {a b : Grp} {γ δ : Route G}
    (ℓ : Labeling D γ a) (m : Labeling D δ b)
    (h : Disjoint γ.cells.toFinset δ.cells.toFinset) (σ : I ≃ J) :
    rate ℓ (ract σ m.perm) = rate ℓ σ := by
  apply a4_rate_congr
  intro i hi
  have hn : i ∉ m.selected := by
    intro hm
    exact Finset.disjoint_left.mp h (List.mem_toFinset.mpr hi)
      (List.mem_toFinset.mpr (a4_selected_anchor m hm))
  exact congrArg σ (a4_perm_fixed m hn)

lemma a4_exact_combinatorial (hidx : ActiveRouteIndexStatement G D) :
    ExactCombinatorialStatement G D := by
  intro hG R _ a b p q hz
  have hcells := a4_cells_disjoint hG R hz
  have hrows := a4_separated_rows p.2 q.2 hcells
  have hc : p.perm * q.perm = q.perm * p.perm := a4_disjoint_commute hidx p.2 q.2 hrows
  refine ⟨hrows, hc, ?_, ?_⟩
  · unfold conjugate
    rw [← hc, mul_assoc, mul_inv_cancel, mul_one]
  · intro σ
    exact ⟨a4_separated_rate p.2 q.2 hcells σ, a4_separated_rate q.2 p.2 hcells.symm σ⟩

lemma a4_exact_checks (F : Fiber I J P) : ExactChecksStatement G D F := by
  intro hG Rint R hR h1 a b u v hz i hi k hk
  have hd : R < G.dist (D.anch i) (D.anch k) :=
    a4_zero_encounter_far R u.1.toRoute.cells v.1.toRoute.cells (by simpa [JR] using hz)
      (a4_selected_anchor u.2 hi) (a4_selected_anchor v.2 hk)
  apply h1 i k
  · intro he
    rw [he, hG.1] at hd
    omega
  · exact lt_of_le_of_lt hR hd

lemma a4_group_disjoint {a b : Grp} {γ δ : Route G} (hab : a ≠ b)
    (ℓ : Labeling D γ a) (m : Labeling D δ b) : Disjoint ℓ.selected m.selected := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hab ((a4_selected_group ℓ hi).symm.trans (a4_selected_group m hj))

lemma a4_group_matching_fixed {a b : Grp} {δ : Route G} (hab : a ≠ b)
    (m : Labeling D δ b) (σ : I ≃ J) {i : I} (hi : D.grp i = a) :
    ract σ m.perm i = σ i := by
  apply congrArg σ
  apply a4_perm_fixed
  intro hm
  exact hab (hi.symm.trans (a4_selected_group m hm))

lemma a4_group_count {a b : Grp} {δ : Route G} (hab : a ≠ b)
    (m : Labeling D δ b) (σ : I ≃ J) (v : Cell) :
    count D a (ract σ m.perm) v = count D a σ v := by
  exact a4_count_congr σ (ract σ m.perm) v (fun i _ hi => a4_group_matching_fixed hab m σ hi)

lemma a4_group_rate {a b : Grp} {γ δ : Route G} (hab : a ≠ b)
    (ℓ : Labeling D γ a) (m : Labeling D δ b) (σ : I ≃ J) :
    rate ℓ (ract σ m.perm) = rate ℓ σ := by
  apply Finset.prod_congr rfl
  intro k _
  simp only [a4_group_count hab m σ, a4_group_matching_fixed hab m σ (ℓ k).property.2]

lemma a4_cross_one (RM : RouteMap G Skel) {a b : Grp} (hab : a ≠ b)
    (p : LabeledRoute G D a) (q : LabeledRoute G D b) (σ : I ≃ J) :
    (∀ v, count D a (ract σ q.perm) v = count D a σ v) ∧
    bad D a (ract σ q.perm) = bad D a σ ∧ vuln D a (ract σ q.perm) = vuln D a σ ∧
    (∀ Γ, p.R RM (ract σ q.perm) Γ = p.R RM σ Γ) := by
  have hc : ∀ v, count D a (ract σ q.perm) v = count D a σ v := a4_group_count hab q.2 σ
  have hb : bad D a (ract σ q.perm) = bad D a σ := by simp only [bad, hc]
  have hv : vuln D a (ract σ q.perm) = vuln D a σ := by simp only [vuln, hc]
  refine ⟨hc, hb, hv, ?_⟩
  intro Γ
  have hr : rate p.2 (ract σ q.perm) = rate p.2 σ := a4_group_rate hab p.2 q.2 σ
  simp only [LabeledRoute.R, selRate, hb, hr]

lemma a4_cross_part1 (hidx : ActiveRouteIndexStatement G D) (RM : RouteMap G Skel) :
    LemSurgeryCrossPart1Statement G D RM := by
  intro a b hab p q
  have hd := a4_group_disjoint hab p.2 q.2
  refine ⟨hd, a4_disjoint_commute hidx p.2 q.2 hd, ?_⟩
  intro σ
  exact ⟨(a4_cross_one RM hab p q σ).1,
    (a4_cross_one RM hab p q σ).2.1, (a4_cross_one RM hab p q σ).2.2.1,
    (a4_cross_one RM hab p q σ).2.2.2,
    a4_cross_one RM hab.symm q p σ⟩

/-- The deterministic geometry and invariance conclusions of node A4. -/
theorem node_a4 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) : NodeA4Statement G D F RM := by
  intro hidx
  exact ⟨a4_near_far_geometry, a4_exact_combinatorial hidx, a4_exact_checks F,
    a4_cross_part1 hidx RM⟩

end SFLean.Surgery
