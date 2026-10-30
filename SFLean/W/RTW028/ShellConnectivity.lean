module

public import SFLean.Full.Routes.GeometryNodes
public import OAI.Analysis.HardSphere.Geometry.RoundBox

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW028

open SFLean.Full.Routes

def coordinateEquiv : Vertex ≃ OAI.HardSphere.Lattice.Vertex where
  toFun := Cell.coord
  invFun := fun x => ⟨x⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

lemma face_iff_nearestStep (x y : Vertex) :
    face x y ↔ OAI.HardSphere.Lattice.nearestStep (coordinateEquiv x) (coordinateEquiv y) := by
  constructor
  · rintro ⟨i, hi, hr⟩
    refine ⟨i, ?_, hr⟩
    change (x.coord i - y.coord i).natAbs = 1 at hi
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  · rintro ⟨i, hi, hr⟩
    refine ⟨i, ?_, hr⟩
    change (x.coord i - y.coord i).natAbs = 1
    change |coordinateEquiv x i - coordinateEquiv y i| = 1 at hi
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi

lemma dist_le_iff (x y : Vertex) (r : ℕ) :
    SFLean.Full.Routes.dist x y ≤ r ↔
      ∀ i, |coordinateEquiv x i - coordinateEquiv y i| ≤ (r : ℤ) := by
  simp only [SFLean.Full.Routes.dist, Finset.sup_le_iff, Finset.mem_univ, forall_const, coordDist]
  constructor <;> intro h i
  · rw [← Int.natCast_natAbs]
    exact_mod_cast h i
  · have hi := h i
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi

lemma rangeAdj_iff_starStep (x y : Vertex) :
    rangeAdj 1 x y ↔ OAI.HardSphere.Lattice.starStep (coordinateEquiv x) (coordinateEquiv y) := by
  rw [rangeAdj, dist_le_iff]
  constructor
  · rintro ⟨hne, hd⟩
    exact ⟨fun he => hne (coordinateEquiv.injective he), hd⟩
  · rintro ⟨hne, hd⟩
    exact ⟨fun he => hne (congrArg coordinateEquiv he), hd⟩

lemma dist_eq_zero_iff (x y : Vertex) :
    SFLean.Full.Routes.dist x y = 0 ↔ x = y := by
  rw [← Nat.le_zero, dist_le_iff]
  constructor
  · intro h
    apply coordinateEquiv.injective
    funext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h i) (abs_nonneg _)))
  · rintro rfl
    simp

lemma dist_eq_one_iff_starStep (x y : Vertex) :
    SFLean.Full.Routes.dist x y = 1 ↔
      OAI.HardSphere.Lattice.starStep (coordinateEquiv x) (coordinateEquiv y) := by
  rw [← rangeAdj_iff_starStep, rangeAdj]
  have hzero := dist_eq_zero_iff x y
  simp only [ne_eq, ← hzero]
  omega

lemma reach_iff_coordinates (B : Set Vertex) (e : Vertex → Vertex → Prop)
    (f : OAI.HardSphere.Lattice.Vertex → OAI.HardSphere.Lattice.Vertex → Prop)
    (he : ∀ x y, e x y ↔ f (coordinateEquiv x) (coordinateEquiv y)) (x y : Vertex) :
    Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ e a b) x y ↔
      OAI.HardSphere.Lattice.withinReach f (coordinateEquiv '' B)
        (coordinateEquiv x) (coordinateEquiv y) := by
  constructor
  · exact Relation.ReflTransGen.lift coordinateEquiv
      (fun a b hab => ⟨⟨a, hab.1, rfl⟩, ⟨b, hab.2.1, rfl⟩, (he a b).mp hab.2.2⟩) x y
  · intro h
    have hh := Relation.ReflTransGen.lift coordinateEquiv.symm
      (p := fun a b => a ∈ B ∧ b ∈ B ∧ e a b)
      (fun a b hab => ⟨Set.mem_image_equiv.mp hab.1, Set.mem_image_equiv.mp hab.2.1,
        (he _ _).mpr (by simpa only [Equiv.apply_symm_apply] using hab.2.2)⟩)
      (coordinateEquiv x) (coordinateEquiv y) h
    simpa only [Function.onFun, Equiv.symm_apply_apply] using hh

lemma nnReach_iff_coordinates (B : Set Vertex) (x y : Vertex) :
    nnReach B x y ↔ x ∈ B ∧ y ∈ B ∧
      OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.nearestStep
        (coordinateEquiv '' B) (coordinateEquiv x) (coordinateEquiv y) := by
  rw [nnReach, reach_iff_coordinates B face _ face_iff_nearestStep]

lemma connected_coordinates (B : Set Vertex) (hB : connected 1 B) :
    OAI.HardSphere.Lattice.starConnected (coordinateEquiv '' B) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (reach_iff_coordinates B (rangeAdj 1) _ rangeAdj_iff_starStep x y).mp
    (hB.2 x hx y hy).2.2

lemma coordinateFinset_coe (C : Finset Vertex) :
    (↑(C.map coordinateEquiv.toEmbedding) : Set OAI.HardSphere.Lattice.Vertex) =
      coordinateEquiv '' (C : Set Vertex) := by
  simp

lemma coordinateFinset_compl (C : Finset Vertex) :
    coordinateEquiv '' (C : Set Vertex)ᶜ =
      (↑(C.map coordinateEquiv.toEmbedding) : Set OAI.HardSphere.Lattice.Vertex)ᶜ := by
  rw [coordinateFinset_coe, Equiv.image_compl]

lemma avoidingReach_iff (C : Finset Vertex) (x y : Vertex) (hx : x ∉ C) :
    OAI.HardSphere.Lattice.avoidingReach (C.map coordinateEquiv.toEmbedding)
        (coordinateEquiv x) (coordinateEquiv y) ↔ nnReach (C : Set Vertex)ᶜ x y := by
  rw [nnReach_iff_coordinates, coordinateFinset_compl]
  constructor
  · intro h
    have hx' : coordinateEquiv x ∉ C.map coordinateEquiv.toEmbedding := by
      simpa using hx
    have hy' := OAI.HardSphere.Lattice.withinReach_end
      (D := (↑(C.map coordinateEquiv.toEmbedding))ᶜ) hx' h
    exact ⟨hx, by simpa using hy', h⟩
  · exact fun h => h.2.2

lemma component_coordinates (C : Finset Vertex) (x : Vertex) (hx : x ∉ C) :
    coordinateEquiv '' {y | nnReach (C : Set Vertex)ᶜ x y} =
      {z | OAI.HardSphere.Lattice.avoidingReach (C.map coordinateEquiv.toEmbedding)
        (coordinateEquiv x) z} := by
  ext z
  rw [Set.mem_image_equiv]
  simpa only [Set.mem_ofPred_eq, Equiv.apply_symm_apply] using
    (avoidingReach_iff C x (coordinateEquiv.symm z) hx).symm

lemma exterior_iff_coordinates (C : Finset Vertex) (x : Vertex) :
    x ∈ exterior (C : Set Vertex) ↔ coordinateEquiv x ∈
      OAI.HardSphere.Lattice.exterior (C.map coordinateEquiv.toEmbedding) := by
  constructor
  · rintro ⟨hx, hi⟩
    refine ⟨by simpa using hx, ?_⟩
    rw [← component_coordinates C x hx]
    exact hi.image coordinateEquiv.injective.injOn
  · rintro ⟨hx, hi⟩
    have hx' : x ∉ C := by simpa using hx
    refine ⟨hx', ?_⟩
    rw [← component_coordinates C x hx'] at hi
    exact Set.Infinite.of_image coordinateEquiv hi

lemma shell_iff_coordinates (C : Finset Vertex) (x : Vertex) :
    x ∈ shell (C : Set Vertex) ↔ coordinateEquiv x ∈
      OAI.HardSphere.Lattice.exteriorShell (C.map coordinateEquiv.toEmbedding) := by
  constructor
  · rintro ⟨hx, c, hc, hd⟩
    refine ⟨(exterior_iff_coordinates C x).mp hx, coordinateEquiv c,
      by simpa using hc, ?_⟩
    exact OAI.HardSphere.Lattice.starStep_symm ((dist_eq_one_iff_starStep x c).mp hd)
  · rintro ⟨hx, z, hz, hd⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hz
    refine ⟨(exterior_iff_coordinates C x).mpr hx, c, hc, ?_⟩
    exact (dist_eq_one_iff_starStep x c).mpr (OAI.HardSphere.Lattice.starStep_symm hd)

lemma shell_coordinates (C : Finset Vertex) :
    coordinateEquiv '' shell (C : Set Vertex) =
      OAI.HardSphere.Lattice.exteriorShell (C.map coordinateEquiv.toEmbedding) := by
  ext z
  rw [Set.mem_image_equiv]
  simpa only [Equiv.apply_symm_apply] using shell_iff_coordinates C (coordinateEquiv.symm z)

theorem ShellConnectivityStatement_holds : SFLean.Full.Routes.ShellConnectivityStatement := by
  intro C hC x hx y hy
  have hD : OAI.HardSphere.Lattice.starConnected
      (↑(C.map coordinateEquiv.toEmbedding) : Set OAI.HardSphere.Lattice.Vertex) := by
    rw [coordinateFinset_coe]
    exact connected_coordinates (C : Set Vertex) hC
  have hpath := OAI.HardSphere.Lattice.exteriorShell_NNConnected
    (C.map coordinateEquiv.toEmbedding) hD
    (coordinateEquiv x) ((shell_iff_coordinates C x).mp hx)
    (coordinateEquiv y) ((shell_iff_coordinates C y).mp hy)
  rw [← shell_coordinates] at hpath
  exact (nnReach_iff_coordinates (shell C) x y).mpr ⟨hx, hy, hpath⟩

end SFLean.Full.W.RTW028
