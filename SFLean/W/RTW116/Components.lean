module

public import SFLean.W.RTW116.Metric

@[expose] public section

namespace SFLean.Full.W.RTW116

open SFLean.Full.Routes

lemma reaches_self {K r : ℕ} {B : Set (Cell K)} {x : Cell K}
    (hx : x ∈ B) : reaches r B x x :=
  ⟨hx, hx, .refl⟩

lemma reaches_trans {K r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hxy : reaches r B x y) (hyz : reaches r B y z) : reaches r B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

lemma reaches_of_dist_le {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : Routes.dist x y ≤ r) : reaches r B x y := by
  by_cases he : x = y
  · subst y
    exact reaches_self hx
  · exact ⟨hx, hy, .single ⟨hx, hy, he, hxy⟩⟩

lemma reaches_symm {K r : ℕ} {B : Set (Cell K)} {x y : Cell K}
    (h : reaches r B x y) : reaches r B y x := by
  rcases h with ⟨hx, hy, hxy⟩
  refine ⟨hy, hx, ?_⟩
  clear hx hy
  induction hxy using Relation.ReflTransGen.trans_induction_on with
  | refl => exact .refl
  | @single a b hab =>
      exact .single ⟨hab.2.1, hab.1, hab.2.2.1.symm, by
        simpa only [cell_dist_symm] using hab.2.2.2⟩
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

lemma reaches_mono {K r s : ℕ} {B V : Set (Cell K)} {x y : Cell K}
    (hBV : B ⊆ V) (hrs : r ≤ s) (h : reaches r B x y) : reaches s V x y := by
  rcases h with ⟨hx, hy, hxy⟩
  refine ⟨hBV hx, hBV hy, ?_⟩
  clear hx hy
  induction hxy with
  | refl => exact .refl
  | @tail a b hab hp ih =>
      exact ih.tail ⟨hBV hp.1, hBV hp.2.1, hp.2.2.1, hp.2.2.2.trans hrs⟩

lemma mem_met_components_iff {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {C : Set (Cell K)} : C ∈ metComponents B P ↔
      ∃ a ∈ P, a ∈ B ∧ C = component 1 B a := by
  classical
  simp [metComponents, eq_comm, and_assoc]

lemma explored_new_cell {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)} {x : Cell K}
    (hx : x ∈ explored B P) (hxP : x ∉ cells P) :
    ∃ a ∈ P, ∃ u ∈ B, reaches 1 B u a ∧ Routes.dist x u ≤ 1 := by
  rcases hx with hx | ⟨u, hu, hxu⟩
  · exact False.elim (hxP hx)
  · rcases Set.mem_iUnion.mp hu with ⟨C, hu⟩
    rcases Set.mem_iUnion.mp hu with ⟨hC, hu⟩
    rcases mem_met_components_iff.mp hC with ⟨a, haP, haB, rfl⟩
    exact ⟨a, haP, u, hu.2.1, reaches_symm hu, hxu⟩

end SFLean.Full.W.RTW116
