module

public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

namespace SFLean.Full.W.RTW033

open SFLean.Full.Routes

lemma coordDist_eq_minAbs (K : ℕ) (x y : Cell K) (i : Fin 3) :
    coordDist x y i = (x.coord i - y.coord i).valMinAbs.natAbs := by
  cases K with
  | zero => rfl
  | succ k =>
    change min (Nat.dist (x.coord i).val (y.coord i).val)
      (k + 1 - Nat.dist (x.coord i).val (y.coord i).val) = _
    rcases le_total (y.coord i).val (x.coord i).val with h | h
    · rw [Nat.dist_eq_sub_of_le_right h, ZMod.valMinAbs_natAbs_eq_min,
        ZMod.val_sub h]
    · rw [Nat.dist_eq_sub_of_le h, ← ZMod.natAbs_valMinAbs_neg, neg_sub,
        ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h]

lemma project_dist_le (K : ℕ) (x y : Vertex) :
    dist (project K x) (project K y) ≤ dist x y := by
  cases K with
  | zero => exact le_rfl
  | succ k =>
    apply Finset.sup_le
    intro i _
    rw [coordDist_eq_minAbs]
    change ((intCoord x i : ZMod (k+1)) -
      (intCoord y i : ZMod (k+1))).valMinAbs.natAbs ≤ _
    rw [← Int.cast_sub]
    apply le_trans (ZMod.natAbs_min_of_le_div_two _ _ _
      (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _))
    exact Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)

lemma reaches_project {K r : ℕ} {B : Set (Cell K)} {x y : Vertex}
    (hxy : reaches r (project K ⁻¹' B) x y) :
    reaches r B (project K x) (project K y) := by
  refine ⟨hxy.1, hxy.2.1, hxy.2.2.lift' (project K) ?_⟩
  intro a b hab
  change Relation.ReflTransGen _ (project K a) (project K b)
  by_cases he : project K a = project K b
  · rw [he]
  · exact .single ⟨hab.1, hab.2.1, he, (project_dist_le K a b).trans hab.2.2.2⟩

lemma reaches_mono {K r : ℕ} {A B : Set (Cell K)} {x y : Cell K}
    (hAB : A ⊆ B) (hxy : reaches r A x y) : reaches r B x y := by
  exact ⟨hAB hxy.1, hAB hxy.2.1,
    Relation.ReflTransGen.mono
      (fun _ _ hab => ⟨hAB hab.1, hAB hab.2.1, hab.2.2⟩) x y hxy.2.2⟩

lemma reaches_trans {K r : ℕ} {B : Set (Cell K)} {x y z : Cell K}
    (hxy : reaches r B x y) (hyz : reaches r B y z) : reaches r B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

lemma component_subset {K r : ℕ} {B C : Set (Cell K)}
    (hC : isComponent r B C) : C ⊆ B := by
  rcases hC with ⟨x, _, rfl⟩
  exact fun _ hy => hy.2.1

lemma component_closed {K r : ℕ} {B C : Set (Cell K)}
    (hC : isComponent r B C) {x y : Cell K} (hx : x ∈ C)
    (hxy : reaches r B x y) : y ∈ C := by
  rcases hC with ⟨z, _, rfl⟩
  exact reaches_trans hx hxy

lemma reaches_preimage_component {K r : ℕ} {B C : Set (Cell K)}
    (hC : isComponent r B C) {x y : Vertex} (hx : project K x ∈ C)
    (hxy : reaches r (project K ⁻¹' B) x y) :
    reaches r (project K ⁻¹' C) x y := by
  rcases hxy with ⟨hxB, hyB, hxy⟩
  clear hxB hyB
  induction hxy with
  | refl => exact ⟨hx, hx, .refl⟩
  | @tail a b hxa hab ih =>
    have hb : project K b ∈ C :=
      component_closed hC ih.2.1 (reaches_project ⟨hab.1, hab.2.1, .single hab⟩)
    exact ⟨hx, hb, ih.2.2.tail ⟨ih.2.1, hb, hab.2.2⟩⟩

lemma isComponent_preimage {K r : ℕ} {B C : Set (Cell K)} {D : Set Vertex}
    (hC : isComponent r B C) (hD : isComponent r (project K ⁻¹' C) D) :
    isComponent r (project K ⁻¹' B) D := by
  rcases hD with ⟨x, hx, rfl⟩
  refine ⟨x, component_subset hC hx, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    exact reaches_mono (Set.preimage_mono (component_subset hC)) hy
  · intro y hy
    exact reaches_preimage_component hC hx hy

theorem LiftFieldComponentStatement_holds :
    SFLean.Full.Routes.LiftFieldComponentStatement := by
  intro K B C _ _ hC D hD
  exact isComponent_preimage hC hD

end SFLean.Full.W.RTW033
