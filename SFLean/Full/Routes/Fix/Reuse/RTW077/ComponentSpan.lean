module

-- Reused proof work from RTW077.
public import SFLean.Full.Routes.GeometryNodes

@[expose] public section

noncomputable section

open scoped Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW077

open SFLean.Full.Routes

theorem integer_dist_symm (x y : Vertex) : Routes.dist x y = Routes.dist y x := by
  unfold Routes.dist
  apply Finset.sup_congr rfl
  intro i _
  change (intCoord x i - intCoord y i).natAbs = (intCoord y i - intCoord x i).natAbs
  rw [← Int.natAbs_neg, neg_sub]

theorem integer_component_path_symm (r : ℕ) (B : Set Vertex) (x y : Vertex)
    (h : Relation.ReflTransGen
      (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) x y) :
    Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) y x := by
  induction h with
  | refl => exact .refl
  | @tail a b hxa hab ih =>
    apply Relation.ReflTransGen.trans (.single ?_) ih
    refine ⟨hab.2.1, hab.1, Ne.symm hab.2.2.1, ?_⟩
    rw [integer_dist_symm]
    exact hab.2.2.2

theorem path_within_integer_component (r : ℕ) (B : Set Vertex) (v x y : Vertex)
    (hx : x ∈ component r B v)
    (h : Relation.ReflTransGen
      (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) x y) :
    Relation.ReflTransGen
      (fun a b => a ∈ component r B v ∧ b ∈ component r B v ∧ rangeAdj r a b) x y := by
  induction h with
  | refl => exact .refl
  | @tail a b hxa hab ih =>
    have ha : a ∈ component r B v := ⟨hx.1, hab.1, hx.2.2.trans hxa⟩
    have hb : b ∈ component r B v := ⟨hx.1, hab.2.1, (hx.2.2.trans hxa).tail hab⟩
    exact ih.tail ⟨ha, hb, hab.2.2⟩

theorem integer_component_connected (r : ℕ) (B : Set Vertex) (v : Vertex) (hv : v ∈ B) :
    connected r (component r B v) := by
  have hvC : v ∈ component r B v := ⟨hv, hv, .refl⟩
  refine ⟨⟨v, hvC⟩, ?_⟩
  intro x hx y hy
  refine ⟨hx, hy, ?_⟩
  exact path_within_integer_component r B v x y hx
    ((integer_component_path_symm r B v x hx.2.2).trans hy.2.2)

theorem finite_component_coordinate_span (hspan : ComponentSpanStatement)
    (B : Set Vertex) (v : Vertex) (hv : v ∈ B)
    (hfin : (component 1 B v).Finite) (x : Vertex) (hx : x ∈ component 1 B v)
    (y : Vertex) (hy : y ∈ component 1 B v) (i : Fin 3) :
    (intCoord y i - intCoord x i).natAbs < (component 1 B v).ncard := by
  let F := hfin.toFinset
  have hc : connected 1 (F : Set Vertex) := by
    simpa [F] using integer_component_connected 1 B v hv
  have hd : Routes.dist x y ≤ F.card - 1 := by
    simpa only [one_mul] using hspan 0 1 F (Or.inl rfl) hc x
      (hfin.mem_toFinset.mpr hx) y (hfin.mem_toFinset.mpr hy)
  have hcoord : (intCoord y i - intCoord x i).natAbs ≤ Routes.dist x y := by
    have h := Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)
    change (intCoord x i - intCoord y i).natAbs ≤ Routes.dist x y at h
    omega
  have hpos : 0 < (component 1 B v).ncard := (Set.ncard_pos hfin).mpr ⟨x, hx⟩
  have he : (component 1 B v).ncard = F.card := Set.ncard_eq_toFinset_card _ hfin
  omega

end SFLean.Full.Routes.Fix.Reuse.RTW077
