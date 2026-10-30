module

-- Reused proof work from RTW030.
public import SFLean.Full.Routes.GeometryNodes
public import OAI.Analysis.HardSphere.Geometry.RoundBox

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes OAI.HardSphere

namespace SFLean.Full.Routes.Fix.Reuse.RTW030

def coordEquiv : Vertex ≃ Lattice.Vertex where
  toFun := intCoord
  invFun := ofInt
  left_inv := by rintro ⟨x⟩; rfl
  right_inv := by intro x; rfl

def coordFinset (C : Finset Vertex) : Finset Lattice.Vertex :=
  C.image coordEquiv

@[simp] theorem mem_coordFinset (C : Finset Vertex) (x : Vertex) :
    coordEquiv x ∈ coordFinset C ↔ x ∈ C := by
  simp [coordFinset, coordEquiv.injective.eq_iff]

@[simp] theorem card_coordFinset (C : Finset Vertex) :
    (coordFinset C).card = C.card :=
  Finset.card_image_of_injective _ coordEquiv.injective

@[simp] theorem mem_coordFinset_symm (C : Finset Vertex) (x : Lattice.Vertex) :
    x ∈ coordFinset C ↔ coordEquiv.symm x ∈ C := by
  simpa using mem_coordFinset C (coordEquiv.symm x)

theorem face_coord (x y : Vertex) :
    face x y ↔ Lattice.nearestStep (coordEquiv x) (coordEquiv y) := by
  unfold face Lattice.nearestStep
  change (∃ i, (intCoord x i - intCoord y i).natAbs = 1 ∧
    ∀ j, j ≠ i → intCoord x j = intCoord y j) ↔ _
  simp only [← Int.natCast_inj, Int.natCast_natAbs, Nat.cast_one]
  rfl

theorem rangeAdj_coord (x y : Vertex) :
    rangeAdj 1 x y ↔ Lattice.starStep (coordEquiv x) (coordEquiv y) := by
  unfold rangeAdj Routes.dist Lattice.starStep
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_const]
  change (x ≠ y ∧ ∀ i, (intCoord x i - intCoord y i).natAbs ≤ 1) ↔ _
  simp only [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_one]
  exact and_congr (not_congr coordEquiv.injective.eq_iff.symm) Iff.rfl

theorem dist_one_coord (x y : Vertex) :
    Routes.dist x y = 1 ↔ Lattice.starStep (coordEquiv x) (coordEquiv y) := by
  rw [← rangeAdj_coord]
  constructor
  · intro h
    refine ⟨?_, h.le⟩
    intro he
    subst y
    change Finset.univ.sup (fun i : Fin 3 => (intCoord x i - intCoord x i).natAbs) = 1 at h
    simp [Finset.sup_const Finset.univ_nonempty] at h
  · rintro ⟨hne, hle⟩
    have hpos : 0 < Routes.dist x y := by
      by_contra h
      have hz : Routes.dist x y = 0 := by omega
      apply hne
      apply coordEquiv.injective
      funext i
      change intCoord x i = intCoord y i
      have hi := Finset.le_sup (s := Finset.univ) (f := coordDist x y)
        (Finset.mem_univ i)
      change (intCoord x i - intCoord y i).natAbs ≤ Routes.dist x y at hi
      rw [hz] at hi
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega))
    omega

theorem avoiding_coord (C : Finset Vertex) (x y : Vertex) :
    Relation.ReflTransGen (fun a b => a ∉ C ∧ b ∉ C ∧ face a b) x y ↔
      Lattice.avoidingReach (coordFinset C) (coordEquiv x) (coordEquiv y) := by
  constructor
  · intro h
    exact h.lift coordEquiv (by
      intro a b hab
      exact ⟨by simpa using hab.1, by simpa using hab.2.1,
        (face_coord a b).mp hab.2.2⟩)
  · intro h
    have hh := h.lift (p := fun a b : Vertex => a ∉ C ∧ b ∉ C ∧ face a b)
      coordEquiv.symm (by
      intro a b hab
      refine ⟨?_, ?_, ?_⟩
      · simpa using hab.1
      · simpa using hab.2.1
      · exact (face_coord _ _).mpr (by simpa using hab.2.2))
    simpa [Function.onFun] using hh

theorem nnReach_coord (C : Finset Vertex) (x y : Vertex) (hx : x ∉ C) :
    nnReach (C : Set Vertex)ᶜ x y ↔
      Lattice.avoidingReach (coordFinset C) (coordEquiv x) (coordEquiv y) := by
  constructor
  · intro h
    exact (avoiding_coord C x y).mp h.2.2
  · intro h
    have h' := (avoiding_coord C x y).mpr h
    have hend : y ∉ C := by
      cases h' with
      | refl => exact hx
      | tail _ hs => exact hs.2.1
    exact ⟨hx, hend, h'⟩

theorem exterior_coord (C : Finset Vertex) (x : Vertex) :
    x ∈ exterior C ↔ coordEquiv x ∈ Lattice.exterior (coordFinset C) := by
  have heq (hx : x ∉ C) :
      coordEquiv '' {y | nnReach (C : Set Vertex)ᶜ x y} =
        {y | Lattice.avoidingReach (coordFinset C) (coordEquiv x) y} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (nnReach_coord C x z hx).mp hz
    · intro hy
      refine ⟨coordEquiv.symm y, ?_, by simp⟩
      exact (nnReach_coord C x _ hx).mpr (by simpa using hy)
  constructor
  · rintro ⟨hx, hi⟩
    refine ⟨by simpa using hx, ?_⟩
    rw [← heq hx]
    exact hi.image coordEquiv.injective.injOn
  · rintro ⟨hx, hi⟩
    have hx' : x ∉ C := by simpa using hx
    refine ⟨hx', ?_⟩
    rw [← heq hx'] at hi
    exact (Set.infinite_image_iff coordEquiv.injective.injOn).mp hi

theorem shell_coord (C : Finset Vertex) (x : Vertex) :
    x ∈ shell C ↔ coordEquiv x ∈ Lattice.exteriorShell (coordFinset C) := by
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    refine ⟨(exterior_coord C x).mp hx, coordEquiv y, by simpa using hy, ?_⟩
    exact Lattice.starStep_symm ((dist_one_coord x y).mp hxy)
  · rintro ⟨hx, y, hy, hxy⟩
    refine ⟨(exterior_coord C x).mpr hx, coordEquiv.symm y, by simpa using hy, ?_⟩
    apply (dist_one_coord _ _).mpr
    simpa using Lattice.starStep_symm hxy

theorem shell_image (C : Finset Vertex) :
    coordEquiv '' shell C = Lattice.exteriorShell (coordFinset C) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (shell_coord C y).mp hy
  · intro hx
    exact ⟨coordEquiv.symm x, (shell_coord C _).mpr (by simpa using hx), by simp⟩

theorem shell_finite (C : Finset Vertex) : (shell C).Finite := by
  apply (Set.finite_image_iff coordEquiv.injective.injOn).mp
  rw [shell_image]
  exact Lattice.exteriorShell_finite _

theorem shell_card_le (C : Finset Vertex) : (shell C).ncard ≤ 26 * C.card := by
  rw [← Set.ncard_image_of_injective _ coordEquiv.injective, shell_image]
  simpa using Lattice.exteriorShell_card_le (coordFinset C)

theorem connected_coord (C : Finset Vertex) (hC : connected 1 (C : Set Vertex)) :
    Lattice.starConnected (coordFinset C : Set Lattice.Vertex) := by
  intro x hx y hy
  have hx' : coordEquiv.symm x ∈ C := by simpa using hx
  have hy' : coordEquiv.symm y ∈ C := by simpa using hy
  have h := (hC.2 _ hx' _ hy').2.2
  have h' := h.lift (p := fun a b : Lattice.Vertex =>
      a ∈ coordFinset C ∧ b ∈ coordFinset C ∧ Lattice.starStep a b) coordEquiv (by
    intro a b hab
    exact ⟨by simpa using hab.1, by simpa using hab.2.1,
      (rangeAdj_coord a b).mp hab.2.2⟩)
  simpa [Function.onFun, Lattice.withinReach] using h'

theorem shell_reach (C : Finset Vertex) (hC : connected 1 (C : Set Vertex))
    (a : Vertex) (ha : a ∈ shell C) (b : Vertex) (hb : b ∈ shell C) :
    Lattice.withinReach Lattice.nearestStep (Lattice.exteriorShell (coordFinset C))
      (coordEquiv a) (coordEquiv b) :=
  Lattice.exteriorShell_NNConnected _ (connected_coord C hC) _
    ((shell_coord C a).mp ha) _ ((shell_coord C b).mp hb)

end SFLean.Full.Routes.Fix.Reuse.RTW030
