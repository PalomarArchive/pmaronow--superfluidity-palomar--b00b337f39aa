module

public import SFLean.W.RTW074.LiftComponents
public import OAI.Analysis.HardSphere.Geometry.RoundBox
public import OAI.Analysis.HardSphere.Geometry.DiscreteTorus

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

def vertexEquiv : Vertex ≃ OAI.HardSphere.Lattice.Vertex where
  toFun := Cell.coord
  invFun := ofInt
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl

theorem integer_dist_le_iff {r : ℕ} {x y : Vertex} :
    SFLean.Full.Routes.dist x y ≤ r ↔ ∀ i, |intCoord x i - intCoord y i| ≤ (r : ℤ) := by
  constructor
  · intro h i
    have hi : (intCoord x i - intCoord y i).natAbs ≤ r :=
      (Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)).trans h
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hi
  · intro h
    apply Finset.sup_le
    intro i _
    change (intCoord x i - intCoord y i).natAbs ≤ r
    have hi := h i
    rw [Int.abs_eq_natAbs] at hi
    exact_mod_cast hi

theorem rangeAdj_transport {r : ℕ} {x y : Vertex} :
    rangeAdj r x y ↔ OAI.HardSphere.Lattice.rangeStep r (vertexEquiv x) (vertexEquiv y) := by
  constructor
  · rintro ⟨hne, hdist⟩
    exact ⟨fun he => hne (vertexEquiv.injective he), integer_dist_le_iff.mp hdist⟩
  · rintro ⟨hne, hdist⟩
    exact ⟨fun he => hne (congrArg Cell.coord he), integer_dist_le_iff.mpr hdist⟩

theorem face_transport {x y : Vertex} :
    face x y ↔ OAI.HardSphere.Lattice.nearestStep (vertexEquiv x) (vertexEquiv y) := by
  constructor
  · rintro ⟨i, hi, hrest⟩
    have hi' : (intCoord x i - intCoord y i).natAbs = 1 := hi
    exact ⟨i, by
      change |intCoord x i - intCoord y i| = 1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hi', hrest⟩
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, ?_, hrest⟩
    change (intCoord x i - intCoord y i).natAbs = 1
    change |intCoord x i - intCoord y i| = 1 at hi
    rw [Int.abs_eq_natAbs] at hi
    exact_mod_cast hi

theorem nnReach_transport {C : Set Vertex} {x y : Vertex} :
    nnReach C x y ↔ x ∈ C ∧ y ∈ C ∧
      OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.nearestStep
        (ofInt ⁻¹' C) (vertexEquiv x) (vertexEquiv y) := by
  constructor
  · rintro ⟨hx, hy, hp⟩
    refine ⟨hx, hy, ?_⟩
    clear hx hy
    induction hp with
    | refl => exact .refl
    | tail hab hbc ih => exact ih.tail ⟨hbc.1, hbc.2.1, face_transport.mp hbc.2.2⟩
  · rintro ⟨hx, hy, hp⟩
    refine ⟨hx, hy, ?_⟩
    have hh : Relation.ReflTransGen
        (fun a b : OAI.HardSphere.Lattice.Vertex =>
          ofInt a ∈ C ∧ ofInt b ∈ C ∧ face (ofInt a) (ofInt b)) (vertexEquiv x) (vertexEquiv y) := by
      exact Relation.ReflTransGen.mono
        (fun a b (h : ofInt a ∈ C ∧ ofInt b ∈ C ∧
          OAI.HardSphere.Lattice.nearestStep a b) =>
            ⟨h.1, h.2.1, face_transport.mpr h.2.2⟩) _ _ hp
    have hm := Relation.ReflTransGen.lift
      (p := fun a b : Vertex => a ∈ C ∧ b ∈ C ∧ face a b) ofInt
      (fun _ _ h => h) _ _ hh
    exact hm

theorem exterior_transport (C : Finset Vertex) {x : Vertex} :
    x ∈ exterior (C : Set Vertex) ↔
      (vertexEquiv x) ∈ OAI.HardSphere.Lattice.exterior (C.image vertexEquiv) := by
  have hmem : ∀ z : Vertex, (vertexEquiv z) ∈ C.image vertexEquiv ↔ z ∈ C := by
    intro z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, he⟩
      exact vertexEquiv.injective he ▸ hy
    · intro hz; exact ⟨z, hz, rfl⟩
  have hr : ∀ z : Vertex, x ∉ C →
      (nnReach (C : Set Vertex)ᶜ x z ↔
        OAI.HardSphere.Lattice.avoidingReach (C.image vertexEquiv) (vertexEquiv x) (vertexEquiv z)) := by
    intro z hx
    constructor
    · intro hp
      have hp' := (nnReach_transport.mp hp).2.2
      exact Relation.ReflTransGen.mono
        (fun a b (h : ofInt a ∉ (C : Set Vertex) ∧ ofInt b ∉ (C : Set Vertex) ∧
          OAI.HardSphere.Lattice.nearestStep a b) =>
          ⟨fun ha => h.1 ((hmem (ofInt a)).mp ha),
            fun hb => h.2.1 ((hmem (ofInt b)).mp hb), h.2.2⟩) _ _ hp'
    · intro hp
      have hp' : nnReach (C : Set Vertex)ᶜ x z := by
        have hreach : Relation.ReflTransGen
            (fun a b : Vertex => a ∉ C ∧ b ∉ C ∧ face a b) x z := by
          have hm := Relation.ReflTransGen.lift
            (p := fun a b : Vertex => a ∉ C ∧ b ∉ C ∧ face a b) ofInt
            (fun a b (h : OAI.HardSphere.Lattice.avoidingStep (C.image vertexEquiv) a b) =>
              (⟨fun ha => h.1 ((hmem (ofInt a)).mpr ha),
                fun hb => h.2.1 ((hmem (ofInt b)).mpr hb),
                face_transport.mpr h.2.2⟩ :
                  ofInt a ∉ C ∧ ofInt b ∉ C ∧ face (ofInt a) (ofInt b))) _ _ hp
          exact hm
        have hz : z ∉ C := by
          have hstart : (vertexEquiv x) ∉ C.image vertexEquiv := fun hh => hx ((hmem x).mp hh)
          have hend : (vertexEquiv z) ∉ C.image vertexEquiv := by
            have hp' := hp
            generalize he : (vertexEquiv x) = a at hp' hstart
            generalize he' : (vertexEquiv z) = b at hp' ⊢
            induction hp' with
            | refl => exact hstart
            | tail _ hab _ => exact hab.2.1
          exact fun hz => hend ((hmem z).mpr hz)
        exact ⟨hx, hz, hreach⟩
      exact hp'
  constructor
  · rintro ⟨hx, hinf⟩
    refine ⟨fun hx' => hx ((hmem x).mp hx'), ?_⟩
    have himg := hinf.image vertexEquiv.injective.injOn
    apply himg.mono
    rintro _ ⟨z, hz, rfl⟩
    exact (hr z hx).mp hz
  · rintro ⟨hx, hinf⟩
    have hx' : x ∉ C := fun hh => hx ((hmem x).mpr hh)
    refine ⟨hx', ?_⟩
    have himg := hinf.image vertexEquiv.symm.injective.injOn
    apply himg.mono
    rintro _ ⟨z, hz, rfl⟩
    exact (hr (ofInt z) hx').mpr hz

end SFLean.Full.W.RTW074
