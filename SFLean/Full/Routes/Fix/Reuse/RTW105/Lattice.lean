module

-- Reused proof work from RTW105.
public import SFLean.Full.Routes.Splits
public import Mathlib.Data.List.Chain

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.Routes.Fix.Reuse.RTW105

theorem dist_self (x : Vertex) : dist x x = 0 := by
  simp [SFLean.Full.Routes.dist, coordDist]

theorem natAbs_sub_symm (a b : ℤ) : (a-b).natAbs = (b-a).natAbs := by
  rw [← Int.natAbs_neg (b-a), neg_sub]

theorem dist_symm (x y : Vertex) : dist x y = dist y x := by
  unfold SFLean.Full.Routes.dist
  congr 1
  funext i
  exact natAbs_sub_symm _ _

theorem face_symm {x y : Vertex} (h : face x y) : face y x := by
  rcases h with ⟨i, hi, hj⟩
  refine ⟨i, ?_, fun j hji => (hj j hji).symm⟩
  change (intCoord y i - intCoord x i).natAbs = 1
  rw [natAbs_sub_symm]
  exact hi

theorem face_dist {x y : Vertex} (h : face x y) : dist x y = 1 := by
  rcases h with ⟨i, hi, hj⟩
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hji : j = i
    · simpa [hji] using hi.le
    · simp [coordDist, hj j hji]
  · exact hi ▸ Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)

theorem component_subset (B : Set Vertex) (x : Vertex) : component 1 B x ⊆ B :=
  fun _ h => h.2.1

theorem component_self {B : Set Vertex} {x : Vertex} (hx : x ∈ B) :
    x ∈ component 1 B x := ⟨hx, hx, .refl⟩

theorem reach_reverse {α : Type*} {R : α → α → Prop}
    (hs : ∀ a b, R a b → R b a) {x y : α} (h : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact .refl
  | tail hxy hyz ih => exact ih.head (hs _ _ hyz)

theorem component_eq {B : Set Vertex} {x y : Vertex} (hy : y ∈ component 1 B x) :
    component 1 B y = component 1 B x := by
  have hs : ∀ a b, (a ∈ B ∧ b ∈ B ∧ rangeAdj 1 a b) →
      b ∈ B ∧ a ∈ B ∧ rangeAdj 1 b a := by
    intro a b h
    exact ⟨h.2.1, h.1, h.2.2.1.symm, by simpa [dist_symm] using h.2.2.2⟩
  ext z
  constructor
  · intro hz
    exact ⟨hy.1, hz.2.1, hy.2.2.trans hz.2.2⟩
  · intro hz
    exact ⟨hy.2.1, hz.2.1, (reach_reverse hs hy.2.2).trans hz.2.2⟩

theorem component_connected {B : Set Vertex} {x : Vertex} (hx : x ∈ B) :
    connected 1 (component 1 B x) := by
  refine ⟨⟨x, component_self hx⟩, ?_⟩
  intro a ha b hb
  refine ⟨ha, hb, ?_⟩
  have hab : b ∈ component 1 B a := by rwa [component_eq ha]
  have hp := hab.2.2
  clear hab hb
  induction hp with
  | refl => exact .refl
  | @tail c d hac hcd ih =>
    have hc : c ∈ component 1 B x := by
      rw [← component_eq ha]
      exact ⟨ha.2.1, hcd.1, hac⟩
    have hd : d ∈ component 1 B x := by
      rw [← component_eq ha]
      exact ⟨ha.2.1, hcd.2.1, hac.tail hcd⟩
    exact ih.tail ⟨hc, hd, hcd.2.2⟩

theorem nnReach_symm {S : Set Vertex} {x y : Vertex} (h : nnReach S x y) :
    nnReach S y x := by
  exact ⟨h.2.1, h.1,
    reach_reverse (fun _ _ h => ⟨h.2.1, h.1, face_symm h.2.2⟩) h.2.2⟩

theorem nnReach_trans {S : Set Vertex} {x y z : Vertex}
    (h : nnReach S x y) (g : nnReach S y z) : nnReach S x z :=
  ⟨h.1, g.2.1, h.2.2.trans g.2.2⟩

theorem exterior_of_nnReach {C : Set Vertex} {x y : Vertex}
    (hx : x ∈ exterior C) (hxy : nnReach Cᶜ x y) : y ∈ exterior C := by
  refine ⟨hxy.2.1, hx.2.mono ?_⟩
  intro z hz
  exact nnReach_trans (nnReach_symm hxy) hz

theorem shell_good {B : Set Vertex} {x : Vertex} (hx : x ∈ B) :
    shell (component 1 B x) ⊆ Bᶜ := by
  rintro y ⟨hy, z, hz, hyz⟩ hyB
  apply hy.1
  refine ⟨hx, hyB, hz.2.2.tail ?_⟩
  refine ⟨hz.2.1, hyB, ?_, ?_⟩
  · intro h
    subst y
    simpa [dist_self] using hyz
  · simpa [dist_symm] using hyz.le

theorem chain_reaches {S : Set Vertex} {W : List Vertex}
    (hw : W.IsChain face) (hs : cells W ⊆ S) {a b : Vertex}
    (ha : W.head? = some a) (hb : W.getLast? = some b) : nnReach S a b := by
  induction W generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst a
    cases xs with
    | nil =>
      have hbx : b = x := by simpa using hb.symm
      subst b
      exact ⟨hs (by simp [cells]), hs (by simp [cells]), .refl⟩
    | cons y ys =>
      have hs' : cells (y :: ys) ⊆ S := fun z hz => hs (by simp [cells] at hz ⊢; tauto)
      have htail := ih hw.tail hs' rfl (by simpa using hb)
      exact ⟨hs (by simp [cells]), htail.2.1,
        htail.2.2.head ⟨hs (by simp [cells]), htail.1, hw.rel⟩⟩

theorem openWalk_iff_chain (W : List Vertex) : openWalk W ↔ W.IsChain face := by
  simp only [List.isChain_iff_getElem, openWalk]
  constructor
  · intro h i hi
    simpa [atCell, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by omega : i < W.length)] using h i hi
  · intro h i hi
    simpa [atCell, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by omega : i < W.length)] using h i hi

end SFLean.Full.Routes.Fix.Reuse.RTW105
