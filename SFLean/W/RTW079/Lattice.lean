module

public import SFLean.Full.Routes.RouterNodes
public import OAI.Analysis.HardSphere.Geometry.RoundBox
public import OAI.Analysis.HardSphere.Geometry.DiscreteTorus
public import Mathlib.Order.PiLex
public import Mathlib.Data.List.Lex

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW079

def vertexEquiv : Vertex ≃ (Fin 3 → ℤ) where
  toFun := Cell.coord
  invFun := ofInt
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl

theorem dist_le_iff (x y : Vertex) (r : ℕ) :
    SFLean.Full.Routes.dist x y ≤ r ↔ ∀ i, (intCoord x i - intCoord y i).natAbs ≤ r := by
  simp only [SFLean.Full.Routes.dist, coordDist, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  rfl

theorem dist_refl (x : Vertex) : SFLean.Full.Routes.dist x x = 0 := by
  simp [SFLean.Full.Routes.dist, coordDist]

theorem dist_symm (x y : Vertex) : SFLean.Full.Routes.dist x y = SFLean.Full.Routes.dist y x := by
  unfold SFLean.Full.Routes.dist
  congr 1
  funext i
  change (intCoord x i - intCoord y i).natAbs = (intCoord y i - intCoord x i).natAbs
  rw [← neg_sub (intCoord x i), Int.natAbs_neg]

theorem dist_triangle (x y z : Vertex) : SFLean.Full.Routes.dist x z ≤ SFLean.Full.Routes.dist x y + SFLean.Full.Routes.dist y z := by
  apply (dist_le_iff _ _ _).2
  intro i
  calc
    _ ≤ (intCoord x i - intCoord y i).natAbs +
        (intCoord y i - intCoord z i).natAbs := by
      simpa only [sub_add_sub_cancel] using
        Int.natAbs_add_le (intCoord x i - intCoord y i) (intCoord y i - intCoord z i)
    _ ≤ _ := Nat.add_le_add ((dist_le_iff _ _ _).1 le_rfl i)
      ((dist_le_iff _ _ _).1 le_rfl i)

theorem dist_zero (x y : Vertex) : SFLean.Full.Routes.dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    apply vertexEquiv.injective
    funext i
    have hi := (dist_le_iff x y 0).1 h.le i
    have : intCoord x i = intCoord y i := by omega
    exact this
  · rintro rfl
    exact dist_refl x

theorem face_dictionary (x y : Vertex) :
    face x y ↔ OAI.HardSphere.Lattice.nearestStep (vertexEquiv x) (vertexEquiv y) := by
  change (∃ i, (x.coord i - y.coord i).natAbs = 1 ∧
    ∀ j, j ≠ i → x.coord j = y.coord j) ↔
    ∃ i, |intCoord x i - intCoord y i| = 1 ∧ ∀ j, j ≠ i → x.coord j = y.coord j
  constructor <;> rintro ⟨i, hi, hr⟩ <;> refine ⟨i, ?_, hr⟩
  · change (intCoord x i - intCoord y i).natAbs = 1 at hi
    simpa only [Int.natCast_natAbs, Nat.cast_one] using congrArg (fun n : ℕ => (n : ℤ)) hi
  · exact_mod_cast (show ((intCoord x i - intCoord y i).natAbs : ℤ) = 1 by
      simpa only [Int.natCast_natAbs] using hi)

theorem face_symm {x y : Vertex} (h : face x y) : face y x :=
  (face_dictionary y x).2
    (OAI.HardSphere.Lattice.nearestStep_symm ((face_dictionary x y).1 h))

theorem face_dist {x y : Vertex} (h : face x y) : SFLean.Full.Routes.dist x y = 1 := by
  obtain ⟨i, hi, hr⟩ := h
  apply Nat.le_antisymm
  · apply (dist_le_iff _ _ _).2
    intro j
    by_cases hj : j = i
    · subst j; exact hi.le
    · change (x.coord j - y.coord j).natAbs ≤ 1
      rw [hr j hj, sub_self]
      decide
  · exact hi ▸ Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)

theorem range_dictionary (x y : Vertex) :
    rangeAdj 1 x y ↔ OAI.HardSphere.Lattice.starStep (vertexEquiv x) (vertexEquiv y) := by
  rw [rangeAdj, dist_le_iff]
  unfold OAI.HardSphere.Lattice.starStep
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨fun he => hne (vertexEquiv.injective he), fun i => by
      have := h i
      change |intCoord x i - intCoord y i| ≤ 1
      simpa only [Int.natCast_natAbs] using
        (show ((intCoord x i - intCoord y i).natAbs : ℤ) ≤ 1 by exact_mod_cast this)⟩
  · rintro ⟨hne, h⟩
    exact ⟨fun he => hne (congrArg vertexEquiv he), fun i => by
      have := h i
      change |intCoord x i - intCoord y i| ≤ 1 at this
      exact_mod_cast (show ((intCoord x i - intCoord y i).natAbs : ℤ) ≤ 1 by
        simpa only [Int.natCast_natAbs] using this)⟩

theorem reaches_refl {B : Set Vertex} {x : Vertex} (hx : x ∈ B) : reaches 1 B x x :=
  ⟨hx, hx, .refl⟩

theorem reaches_symm {B : Set Vertex} {x y : Vertex} (h : reaches 1 B x y) :
    reaches 1 B y x := by
  rcases h with ⟨hx, hy, h⟩
  refine ⟨hy, hx, ?_⟩
  clear hx hy
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => exact .refl
  | single h =>
    exact .single ⟨h.2.1, h.1, h.2.2.1.symm,
      by simpa only [dist_symm] using h.2.2.2⟩
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem reaches_trans {B : Set Vertex} {x y z : Vertex}
    (h : reaches 1 B x y) (g : reaches 1 B y z) : reaches 1 B x z :=
  ⟨h.1, g.2.1, h.2.2.trans g.2.2⟩

theorem component_eq {B : Set Vertex} {x y : Vertex} (h : y ∈ component 1 B x) :
    component 1 B y = component 1 B x := by
  ext z
  exact ⟨fun hz => reaches_trans h hz, fun hz => reaches_trans (reaches_symm h) hz⟩

theorem component_subset (B : Set Vertex) (x : Vertex) : component 1 B x ⊆ B :=
  fun _ h => h.2.1

theorem component_connected {B : Set Vertex} {x : Vertex} (hx : x ∈ B) :
    connected 1 (component 1 B x) := by
  refine ⟨⟨x, reaches_refl hx⟩, ?_⟩
  intro y hy z hz
  refine ⟨hy, hz, ?_⟩
  have h := reaches_trans (reaches_symm hy) hz
  have lift : ∀ a b : Vertex,
      Relation.ReflTransGen (fun u v => u ∈ B ∧ v ∈ B ∧ rangeAdj 1 u v) a b →
      a ∈ component 1 B x →
      Relation.ReflTransGen (fun u v => u ∈ component 1 B x ∧
        v ∈ component 1 B x ∧ rangeAdj 1 u v) a b := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact .refl
    | @head a c hac hcb ih =>
      intro ha
      have hc := reaches_trans ha ⟨hac.1, hac.2.1, .single hac⟩
      exact (ih hc).head ⟨ha, hc, hac.2.2⟩
  exact lift y z h.2.2 hy

end SFLean.Full.W.RTW079
