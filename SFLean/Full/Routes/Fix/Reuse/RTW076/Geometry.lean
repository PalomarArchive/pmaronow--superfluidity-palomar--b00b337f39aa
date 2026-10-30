module

-- Reused proof work from RTW076.
public import SFLean.Full.Routes.RouterNodes
public import OAI.Analysis.HardSphere.Geometry.RoundBox

@[expose] public section

noncomputable section

open SFLean.Full.Routes
open scoped Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW076

def vertexEquiv : Vertex ≃ OAI.HardSphere.Lattice.Vertex where
  toFun := Cell.coord
  invFun := fun x => ⟨x⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma dist_le_iff (x y : Vertex) (r : ℕ) :
    dist x y ≤ r ↔ ∀ i, (intCoord x i - intCoord y i).natAbs ≤ r := by
  change (Finset.univ.sup (coordDist x y) ≤ r) ↔ _
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_const]
  rfl

lemma face_iff (x y : Vertex) :
    face x y ↔ OAI.HardSphere.Lattice.nearestStep (vertexEquiv x) (vertexEquiv y) := by
  change (∃ i, (intCoord x i - intCoord y i).natAbs = 1 ∧
    ∀ j, j ≠ i → intCoord x j = intCoord y j) ↔
    (∃ i, |intCoord x i - intCoord y i| = 1 ∧
    ∀ j, j ≠ i → intCoord x j = intCoord y j)
  constructor
  · rintro ⟨i, hi, hr⟩
    refine ⟨i, ?_, hr⟩
    rw [← Int.natCast_natAbs, hi]
    rfl
  · rintro ⟨i, hi, hr⟩
    refine ⟨i, ?_, hr⟩
    exact_mod_cast (Int.natCast_natAbs _).trans hi

lemma rangeAdj_iff (x y : Vertex) :
    rangeAdj 1 x y ↔ OAI.HardSphere.Lattice.starStep (vertexEquiv x) (vertexEquiv y) := by
  rw [rangeAdj, dist_le_iff]
  change (x ≠ y ∧ ∀ i, (intCoord x i - intCoord y i).natAbs ≤ 1) ↔
    (vertexEquiv x ≠ vertexEquiv y ∧ ∀ i, |intCoord x i - intCoord y i| ≤ 1)
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨fun he => hne (vertexEquiv.injective he), fun i => ?_⟩
    rw [← Int.natCast_natAbs]
    exact_mod_cast h i
  · rintro ⟨hne, h⟩
    refine ⟨fun he => hne (congrArg Cell.coord he), fun i => ?_⟩
    have hi := h i
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi

lemma closure_equiv {A D : Type*} (e : A ≃ D)
    (r : A → A → Prop) (s : D → D → Prop)
    (hrs : ∀ x y, r x y ↔ s (e x) (e y)) (x y : A) :
    Relation.ReflTransGen r x y ↔ Relation.ReflTransGen s (e x) (e y) := by
  constructor
  · intro h
    exact Relation.ReflTransGen.lift e (fun _ _ h => (hrs _ _).mp h) x y h
  · intro h
    have h' := Relation.ReflTransGen.lift e.symm (fun a b hab =>
      (hrs (e.symm a) (e.symm b)).mpr (by simpa using hab)) (e x) (e y) h
    change Relation.ReflTransGen r (e.symm (e x)) (e.symm (e y)) at h'
    simpa using h'

lemma nnReach_donor (F : Finset OAI.HardSphere.Lattice.Vertex) (x y : Vertex)
    (hx : vertexEquiv x ∉ F) :
    nnReach (vertexEquiv ⁻¹' (F : Set _)ᶜ) x y ↔
      OAI.HardSphere.Lattice.avoidingReach F (vertexEquiv x) (vertexEquiv y) := by
  have he := closure_equiv vertexEquiv
    (fun a b => vertexEquiv a ∉ F ∧ vertexEquiv b ∉ F ∧ face a b)
    (OAI.HardSphere.Lattice.avoidingStep F)
    (fun a b => by simp only [OAI.HardSphere.Lattice.avoidingStep, face_iff]) x y
  constructor
  · intro h
    exact he.mp h.2.2
  · intro h
    have hy : vertexEquiv y ∉ F := by
      rcases h.cases_tail with he | ⟨z, _, hzy⟩
      · exact he ▸ hx
      · exact hzy.2.1
    exact ⟨hx, hy, he.mpr h⟩

lemma exterior_donor (F : Finset OAI.HardSphere.Lattice.Vertex) (x : Vertex) :
    x ∈ exterior (vertexEquiv ⁻¹' (F : Set _)) ↔
      vertexEquiv x ∈ OAI.HardSphere.Lattice.exterior F := by
  change (vertexEquiv x ∉ F ∧ Set.Infinite {y | nnReach _ x y}) ↔
    (vertexEquiv x ∉ F ∧ Set.Infinite {y | OAI.HardSphere.Lattice.avoidingReach F _ y})
  constructor
  · rintro ⟨hx, hi⟩
    refine ⟨hx, ?_⟩
    have hs : vertexEquiv '' {y | nnReach (vertexEquiv ⁻¹' (F : Set _))ᶜ x y} =
        {y | OAI.HardSphere.Lattice.avoidingReach F (vertexEquiv x) y} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (nnReach_donor F x z hx).mp hz
      · intro hy
        exact ⟨vertexEquiv.symm y, (nnReach_donor F x _ hx).mpr (by simpa using hy),
          vertexEquiv.apply_symm_apply y⟩
    rw [← hs]
    exact hi.image vertexEquiv.injective.injOn
  · rintro ⟨hx, hi⟩
    refine ⟨hx, ?_⟩
    have hs : {y | nnReach (vertexEquiv ⁻¹' (F : Set _))ᶜ x y} =
        vertexEquiv ⁻¹' {y | OAI.HardSphere.Lattice.avoidingReach F (vertexEquiv x) y} := by
      ext y
      exact nnReach_donor F x y hx
    rw [hs]
    exact hi.preimage (fun y _ => vertexEquiv.surjective y)

lemma dist_zero_iff (x y : Vertex) : Routes.dist x y = 0 ↔ x = y := by
  rw [← Nat.le_zero, dist_le_iff]
  constructor
  · intro h
    apply vertexEquiv.injective
    funext i
    have hi := h i
    change intCoord x i = intCoord y i
    omega
  · rintro rfl
    intro i
    simp

lemma dist_one_iff (x y : Vertex) :
    Routes.dist x y = 1 ↔
      OAI.HardSphere.Lattice.starStep (vertexEquiv x) (vertexEquiv y) := by
  rw [← rangeAdj_iff, rangeAdj]
  constructor
  · intro h
    refine ⟨?_, h.le⟩
    rintro rfl
    have hz := (dist_zero_iff x x).mpr rfl
    omega
  · rintro ⟨hne, hle⟩
    have hz : Routes.dist x y ≠ 0 := fun h => hne ((dist_zero_iff x y).mp h)
    omega

lemma shell_donor (F : Finset OAI.HardSphere.Lattice.Vertex) (x : Vertex) :
    x ∈ shell (vertexEquiv ⁻¹' (F : Set _)) ↔
      vertexEquiv x ∈ OAI.HardSphere.Lattice.exteriorShell F := by
  simp only [shell, OAI.HardSphere.Lattice.exteriorShell, Set.mem_setOf_eq,
    exterior_donor]
  constructor
  · rintro ⟨hx, y, hy, hd⟩
    exact ⟨hx, vertexEquiv y, hy,
      OAI.HardSphere.Lattice.starStep_symm ((dist_one_iff x y).mp hd)⟩
  · rintro ⟨hx, y, hy, hd⟩
    refine ⟨hx, vertexEquiv.symm y, by simpa using hy, ?_⟩
    apply (dist_one_iff _ _).mpr
    simpa using OAI.HardSphere.Lattice.starStep_symm hd

lemma donor_representation {C : Set Vertex} (hC : C.Finite) :
    ∃ F : Finset OAI.HardSphere.Lattice.Vertex, C = vertexEquiv ⁻¹' (F : Set _) := by
  refine ⟨(hC.image vertexEquiv).toFinset, ?_⟩
  ext x
  simp

lemma shell_geometry {C : Set Vertex} (hC : C.Finite) (hc : connected 1 C) :
    (shell C).Finite ∧ ∀ a ∈ shell C, ∀ b ∈ shell C, nnReach (shell C) a b := by
  obtain ⟨F, rfl⟩ := donor_representation hC
  have hcon : OAI.HardSphere.Lattice.starConnected (F : Set _) := by
    intro a ha b hb
    have h := (hc.2 (vertexEquiv.symm a) (by simpa using ha)
      (vertexEquiv.symm b) (by simpa using hb)).2.2
    have ht := (closure_equiv vertexEquiv
      (fun x y => x ∈ vertexEquiv ⁻¹' (F : Set _) ∧
        y ∈ vertexEquiv ⁻¹' (F : Set _) ∧ rangeAdj 1 x y)
      (fun x y => x ∈ F ∧ y ∈ F ∧ OAI.HardSphere.Lattice.starStep x y)
      (fun x y => by simp only [Set.mem_preimage, Finset.mem_coe, rangeAdj_iff]) _ _).mp h
    simpa only [Equiv.apply_symm_apply, OAI.HardSphere.Lattice.withinReach,
      Finset.mem_coe] using ht
  have hs : shell (vertexEquiv ⁻¹' (F : Set _)) =
      vertexEquiv ⁻¹' OAI.HardSphere.Lattice.exteriorShell F := by
    ext x
    exact shell_donor F x
  constructor
  · rw [hs]
    exact (OAI.HardSphere.Lattice.exteriorShell_finite F).preimage vertexEquiv.injective.injOn
  · intro a ha b hb
    refine ⟨ha, hb, ?_⟩
    apply (closure_equiv vertexEquiv
      (fun x y => x ∈ shell (vertexEquiv ⁻¹' (F : Set _)) ∧
        y ∈ shell (vertexEquiv ⁻¹' (F : Set _)) ∧ face x y)
      (fun x y => x ∈ OAI.HardSphere.Lattice.exteriorShell F ∧
        y ∈ OAI.HardSphere.Lattice.exteriorShell F ∧ OAI.HardSphere.Lattice.nearestStep x y)
      (fun x y => by simp only [shell_donor, face_iff]) a b).mpr
    exact OAI.HardSphere.Lattice.exteriorShell_NNConnected F hcon
      _ ((shell_donor F a).mp ha) _ ((shell_donor F b).mp hb)

end SFLean.Full.Routes.Fix.Reuse.RTW076
