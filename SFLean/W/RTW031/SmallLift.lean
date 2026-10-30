module

public import SFLean.Full.Routes.GeometryNodes
public import OAI.Analysis.HardSphere.Geometry.DiscreteTorus

@[expose] public section

noncomputable section

open SFLean.Full.Routes
open OAI.HardSphere.Lattice (DiscreteTorus torusRangeGraph periodicLift torusProjection)
open scoped Classical

namespace SFLean.Full.W.RTW031

def coordinateEquiv (K : ℕ) : Cell K ≃ (Fin 3 → ZMod K) where
  toFun := Cell.coord
  invFun := Cell.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

lemma integer_rangeAdj_iff (r : ℕ) (x y : Vertex) :
    rangeAdj r x y ↔ OAI.HardSphere.Lattice.rangeStep r (intCoord x) (intCoord y) := by
  constructor
  · rintro ⟨hne, hdist⟩
    refine ⟨fun h => hne ((coordinateEquiv 0).injective h), fun i => ?_⟩
    have hi := (Finset.le_sup (s := Finset.univ) (f := coordDist x y)
      (Finset.mem_univ i)).trans hdist
    change (intCoord x i - intCoord y i).natAbs ≤ r at hi
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  · rintro ⟨hne, hcoord⟩
    refine ⟨fun h => hne (congrArg intCoord h), Finset.sup_le fun i _ => ?_⟩
    change (intCoord x i - intCoord y i).natAbs ≤ r
    have hi := hcoord i
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi

lemma periodic_coordDist {K : ℕ} [NeZero K] (x y : Cell K) (i : Fin 3) :
    coordDist x y i = (y.coord i - x.coord i).valMinAbs.natAbs := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne K)
  change min (Nat.dist (x.coord i).val (y.coord i).val)
    (k + 1 - Nat.dist (x.coord i).val (y.coord i).val) = _
  by_cases h : (x.coord i).val ≤ (y.coord i).val
  · rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub h,
      Nat.dist_eq_sub_of_le h]
  · have hyx : (y.coord i).val ≤ (x.coord i).val := by omega
    rw [show y.coord i - x.coord i = -(x.coord i - y.coord i) by abel,
      ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natAbs_eq_min,
      ZMod.val_sub hyx, Nat.dist_eq_sub_of_le_right hyx]

lemma periodic_rangeAdj {K r : ℕ} [NeZero K] {x y : Cell K}
    (h : rangeAdj r x y) :
    OAI.HardSphere.Lattice.torusRangeStep K r x.coord y.coord := by
  refine ⟨fun he => h.1 ((coordinateEquiv K).injective he),
    (fun i => (y.coord i - x.coord i).valMinAbs), ?_, ?_⟩
  · intro i
    have hi := (Finset.le_sup (s := Finset.univ) (f := coordDist x y)
      (Finset.mem_univ i)).trans h.2
    rw [periodic_coordDist] at hi
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  · intro i
    rw [ZMod.coe_valMinAbs]
    abel

lemma coordinate_image_mem {K : ℕ} (C : Finset (Cell K)) (x : DiscreteTorus K) :
    x ∈ C.image Cell.coord ↔ Cell.mk x ∈ C := by
  constructor
  · intro hx
    obtain ⟨⟨y⟩, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hy
  · intro hx
    exact Finset.mem_image.mpr ⟨Cell.mk x, hx, rfl⟩

lemma periodic_preconnected {K r : ℕ} [NeZero K] (C : Finset (Cell K))
    (hC : connected r (C : Set (Cell K))) :
    ((torusRangeGraph K r).induce (↑(C.image Cell.coord))).Preconnected := by
  let S := C.image Cell.coord
  have hmem (x : Cell K) (hx : x ∈ C) : x.coord ∈ (S : Set (DiscreteTorus K)) :=
    Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hp : ∀ {x y : Cell K}, Relation.ReflTransGen
      (fun u v => u ∈ C ∧ v ∈ C ∧ rangeAdj r u v) x y →
      ∀ (hx : x ∈ C) (hy : y ∈ C),
      Relation.ReflTransGen ((torusRangeGraph K r).induce (↑S)).Adj
        ⟨x.coord, hmem x hx⟩ ⟨y.coord, hmem y hy⟩ := by
    intro x y h
    induction h with
    | refl => intro hx hy; exact .refl
    | @tail y z hxy hyz ih =>
      intro hx hz
      exact (ih hx hyz.1).tail (periodic_rangeAdj hyz.2.2)
  intro x y
  have hx : Cell.mk x.val ∈ C := (coordinate_image_mem C x.val).mp x.property
  have hy : Cell.mk y.val ∈ C := (coordinate_image_mem C y.val).mp y.property
  exact (SimpleGraph.reachable_iff_reflTransGen _ _).mpr
    (hp (hC.2 _ hx _ hy).2.2 hx hy)

lemma component_periodicLift {K r : ℕ} (C : Finset (Cell K)) (a : Vertex)
    (ha : project K a ∈ C) (x : Vertex) :
    x ∈ component r (project K ⁻¹' (C : Set (Cell K))) a ↔
      intCoord x ∈ periodicLift K r (C.image Cell.coord) (intCoord a) := by
  have hmem (u : Vertex) :
      torusProjection K (intCoord u) ∈ C.image Cell.coord ↔ project K u ∈ C :=
    coordinate_image_mem C _
  constructor
  · rintro ⟨_, hx, hpath⟩
    refine ⟨(hmem x).mpr hx, ?_⟩
    exact Relation.ReflTransGen.lift intCoord
      (fun u v h => ⟨(hmem u).mpr h.1, (hmem v).mpr h.2.1,
        (integer_rangeAdj_iff r u v).mp h.2.2⟩) a x hpath
  · rintro ⟨hx, hpath⟩
    refine ⟨ha, (hmem x).mp hx, ?_⟩
    exact Relation.ReflTransGen.lift ofInt
      (fun u v h => ⟨(hmem (ofInt u)).mp h.1, (hmem (ofInt v)).mp h.2.1,
        (integer_rangeAdj_iff r (ofInt u) (ofInt v)).mpr h.2.2⟩)
      (intCoord a) (intCoord x) hpath

/-- Finite rooted lifts, projection bijectivity, and the coordinate span bound. -/
theorem SmallLiftStatement_holds : SFLean.Full.Routes.SmallLiftStatement := by
  intro K r C hr hK hsmall hC a ha
  let : NeZero K := ⟨by omega⟩
  let S := C.image Cell.coord
  have hcard : S.card = C.card :=
    Finset.card_image_of_injective C (coordinateEquiv K).injective
  have hroot : torusProjection K (intCoord a) ∈ S :=
    (coordinate_image_mem C _).mpr ha
  obtain ⟨F, hF, hBij, hspan⟩ := OAI.HardSphere.Lattice.small_periodic_lifts
    hK S (by simpa only [hcard] using hsmall) (periodic_preconnected C hC)
    (intCoord a) hroot
  let D := component r (project K ⁻¹' (C : Set (Cell K))) a
  have he (x : Vertex) : x ∈ D ↔ intCoord x ∈ F := by
    change x ∈ D ↔ intCoord x ∈ (F : Set OAI.HardSphere.Lattice.Vertex)
    rw [hF]
    exact component_periodicLift C a ha x
  refine ⟨Set.Finite.of_injOn (fun x hx => (he x).mp hx)
    (coordinateEquiv 0).injective.injOn F.finite_toSet, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact (coordinate_image_mem C _).mp (hBij.1 ((he x).mp hx))
    · intro x hx y hy hxy
      apply (coordinateEquiv 0).injective
      exact hBij.2.1 ((he x).mp hx) ((he y).mp hy) (congrArg Cell.coord hxy)
    · intro y hy
      obtain ⟨z, hz, hzproj⟩ := hBij.2.2 (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      refine ⟨ofInt z, (he _).mpr hz, ?_⟩
      exact (coordinateEquiv K).injective hzproj
  · intro x hx y hy i
    have h := hspan _ ((he x).mp hx) _ ((he y).mp hy) i
    simpa only [hcard] using h

end SFLean.Full.W.RTW031
