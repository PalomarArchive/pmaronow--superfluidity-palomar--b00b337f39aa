module

public import SFLean.W.RTW074.ComponentFacts

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem periodic_coord_next (k : ℕ) (hk : 2 ≤ k) (a : ZMod (k + 1)) :
    min (Nat.dist a.val (a + 1).val) (k + 1 - Nat.dist a.val (a + 1).val) ≤ 1 := by
  have ha := ZMod.val_lt a
  have h1 : (1 : ZMod (k + 1)).val = 1 := by
    exact ZMod.val_natCast_of_lt (by omega : 1 < k + 1)
  by_cases hlt : a.val + 1 < k + 1
  · rw [ZMod.val_add, h1, Nat.mod_eq_of_lt hlt]
    simp only [Nat.dist]
    omega
  · have heq : a.val + 1 = k + 1 := by omega
    rw [ZMod.val_add, h1, heq, Nat.mod_self]
    simp only [Nat.dist]
    omega

theorem project_near_one {K : ℕ} (hK : 3 ≤ K) {x y : Vertex}
    (h : SFLean.Full.Routes.dist x y ≤ 1) :
    SFLean.Full.Routes.dist (project K x) (project K y) ≤ 1 := by
  cases K with
  | zero => omega
  | succ k =>
    apply Finset.sup_le
    intro i _
    have hi : (intCoord x i - intCoord y i).natAbs ≤ 1 := by
      exact (Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)).trans h
    have hd : intCoord x i = intCoord y i ∨ intCoord x i = intCoord y i + 1 ∨
        intCoord y i = intCoord x i + 1 := by omega
    change min (Nat.dist (intCoord x i : ZMod (k + 1)).val
      (intCoord y i : ZMod (k + 1)).val)
      (k + 1 - Nat.dist (intCoord x i : ZMod (k + 1)).val
        (intCoord y i : ZMod (k + 1)).val) ≤ 1
    rcases hd with he | he | he
    · simp only [he, Nat.dist_self, min_eq_left (Nat.zero_le _), Nat.zero_le]
    · rw [he, Int.cast_add, Int.cast_one, Nat.dist_comm]
      exact periodic_coord_next k (by omega) _
    · rw [he, Int.cast_add, Int.cast_one]
      exact periodic_coord_next k (by omega) _

theorem component_mono {K : ℕ} {r : ℕ} {B B' : Set (Cell K)} (h : B ⊆ B')
    (x : Cell K) : component r B x ⊆ component r B' x := by
  intro y hy
  refine ⟨h hy.1, h hy.2.1, ?_⟩
  exact Relation.ReflTransGen.mono
    (fun a b (hab : a ∈ B ∧ b ∈ B ∧ rangeAdj r a b) =>
      (⟨h hab.1, h hab.2.1, hab.2.2⟩ : a ∈ B' ∧ b ∈ B' ∧ rangeAdj r a b)) x y hy.2.2

theorem component_project {K : ℕ} (hK : 3 ≤ K) (B : Set (Cell K))
    {x y : Vertex} (hy : y ∈ component 1 (project K ⁻¹' B) x) :
    project K y ∈ component 1 B (project K x) := by
  have hp := hy.2.2
  refine ⟨hy.1, hy.2.1, ?_⟩
  clear hy
  induction hp with
  | refl => exact .refl
  | @tail a b hab hbc ih =>
    by_cases he : project K a = project K b
    · exact he ▸ ih
    · exact ih.tail ⟨hbc.1, hbc.2.1, he, project_near_one hK hbc.2.2.2⟩

theorem lifted_component_restrict {K : ℕ} (hK : 3 ≤ K) (B : Set (Cell K))
    {x : Vertex} (hx : project K x ∈ B) :
    component 1 (project K ⁻¹' (component 1 B (project K x))) x =
      component 1 (project K ⁻¹' B) x := by
  apply Set.Subset.antisymm
  · exact component_mono (Set.preimage_mono (component_subset 1 B (project K x))) x
  · intro y hy
    have hp := hy.2.2
    refine ⟨component_self hx, component_project hK B hy, ?_⟩
    clear hy
    induction hp with
    | refl => exact .refl
    | @tail a b hab hbc ih =>
      have ha : project K a ∈ component 1 B (project K x) :=
        component_project hK B ⟨hx, hbc.1, hab⟩
      have hb : project K b ∈ component 1 B (project K x) :=
        component_project hK B ⟨hx, hbc.2.1, hab.tail hbc⟩
      exact ih.tail ⟨ha, hb, hbc.2.2⟩

theorem met_lift_component_eq {K : ℕ} (hK : 3 ≤ K) {B B' : Set (Cell K)}
    {P : List (Cell K)} (h : metComponents B P = metComponents B' P)
    {x : Vertex} (hxP : project K x ∈ P) (hxB : project K x ∈ B) :
    component 1 (project K ⁻¹' B) x = component 1 (project K ⁻¹' B') x := by
  have hC := met_component hxP hxB
  have hC' : component 1 B (project K x) ∈ metComponents B' P := h ▸ hC
  have hxB' := (met_eq_membership h hxP).mp hxB
  have he : component 1 B' (project K x) = component 1 B (project K x) := by
    obtain ⟨a, _, ha⟩ := met_isComponent hC'
    have hxa : project K x ∈ component 1 B' a := by
      rw [← ha]
      exact component_self hxB
    exact (component_eq_of_mem hxa).trans ha.symm
  rw [← lifted_component_restrict hK B hxB, ← lifted_component_restrict hK B' hxB', he]

theorem liftFieldComponent_holds : LiftFieldComponentStatement := by
  intro K B C hK _ hC D hD
  obtain ⟨x, hx, rfl⟩ := hD
  have hxB := (by
    obtain ⟨a, _, ha⟩ := hC
    exact component_subset 1 B a (ha ▸ hx) : project K x ∈ B)
  have he : component 1 B (project K x) = (C : Set (Cell K)) := by
    obtain ⟨a, _, ha⟩ := hC
    have hxa : project K x ∈ component 1 B a := ha ▸ hx
    exact (component_eq_of_mem hxa).trans ha.symm
  refine ⟨x, hxB, ?_⟩
  rw [← he]
  exact lifted_component_restrict hK B hxB

end SFLean.Full.W.RTW074
