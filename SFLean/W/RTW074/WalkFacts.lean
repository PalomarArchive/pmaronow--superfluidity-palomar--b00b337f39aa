module

public import SFLean.W.RTW074.PathChoice

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem face_symm {x y : Vertex} (h : face x y) : face y x :=
  face_transport.mpr (OAI.HardSphere.Lattice.nearestStep_symm (face_transport.mp h))

theorem face_dist {x y : Vertex} (h : face x y) : SFLean.Full.Routes.dist x y = 1 := by
  have hstep := OAI.HardSphere.Lattice.nearestStep_star (face_transport.mp h)
  have hnear : rangeAdj 1 x y := rangeAdj_transport.mpr hstep
  exact Nat.le_antisymm hnear.2 (Nat.pos_of_ne_zero
    (fun he => hnear.1 (integer_dist_zero_iff.mp he)))

theorem nnReach_trans {S : Set Vertex} {x y z : Vertex}
    (hxy : nnReach S x y) (hyz : nnReach S y z) : nnReach S x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem nnReach_symm {S : Set Vertex} {x y : Vertex} (h : nnReach S x y) :
    nnReach S y x := by
  have hp := h.2.2
  refine ⟨h.2.1, h.1, ?_⟩
  clear h
  induction hp with
  | refl => exact .refl
  | tail _ hab ih => exact ih.head ⟨hab.2.1, hab.1, face_symm hab.2.2⟩

theorem exterior_of_nnReach {D : Set Vertex} {x y : Vertex}
    (hx : x ∈ exterior D) (hxy : nnReach Dᶜ x y) : y ∈ exterior D := by
  refine ⟨hxy.2.1, hx.2.mono ?_⟩
  intro z hz
  exact nnReach_trans (nnReach_symm hxy) hz

theorem atCell_head {W : List Vertex} {a : Vertex} (h : W.head? = some a) :
    atCell W 0 = a := by
  simp only [atCell, ← List.head?_eq_getElem?, h, Option.getD_some]

theorem atCell_last {W : List Vertex} {a : Vertex} (h : W.getLast? = some a) :
    atCell W (W.length - 1) = a := by
  simp only [atCell, ← List.getLast?_eq_getElem?, h, Option.getD_some]

theorem walk_index_nnReach {W : List Vertex} (hW : openWalk W) {D : Set Vertex}
    {i j : ℕ} (hij : i ≤ j) (hj : j < W.length)
    (havoid : ∀ t, i ≤ t → t ≤ j → atCell W t ∉ D) :
    nnReach Dᶜ (atCell W i) (atCell W j) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨havoid i le_rfl le_rfl, havoid i le_rfl le_rfl, .refl⟩
  | @succ j hij ih =>
    have hp := ih (by omega) (fun t hi ht => havoid t hi (by omega))
    have hface := hW j hj
    exact ⟨hp.1, havoid _ (by omega) le_rfl,
      hp.2.2.tail ⟨hp.2.1, havoid _ (by omega) le_rfl, hface⟩⟩

end SFLean.Full.W.RTW074
