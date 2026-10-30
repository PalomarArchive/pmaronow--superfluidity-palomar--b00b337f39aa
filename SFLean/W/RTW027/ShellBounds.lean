module

public import SFLean.Full.Routes.GeometryNodes
public import OAI.Analysis.HardSphere.Geometry.StarOffsets

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW027

open SFLean.Full.Routes

def vertexEquiv : Vertex ≃ OAI.HardSphere.Lattice.Vertex where
  toFun := Cell.coord
  invFun := ofInt
  left_inv x := by cases x; rfl
  right_inv _ := rfl

def donorCells (C : Finset Vertex) : Finset OAI.HardSphere.Lattice.Vertex :=
  C.image vertexEquiv

@[simp] lemma mem_donorCells (C : Finset Vertex) (x : Vertex) :
    vertexEquiv x ∈ donorCells C ↔ x ∈ C := by
  simp [donorCells, vertexEquiv.injective.eq_iff]

@[simp] lemma donorCells_card (C : Finset Vertex) : (donorCells C).card = C.card :=
  Finset.card_image_of_injective C vertexEquiv.injective

@[simp] lemma mem_donorCells_symm (C : Finset Vertex)
    (x : OAI.HardSphere.Lattice.Vertex) :
    vertexEquiv.symm x ∈ C ↔ x ∈ donorCells C := by
  simpa only [Equiv.apply_symm_apply] using
    (mem_donorCells C (vertexEquiv.symm x)).symm

lemma face_iff_nearestStep (x y : Vertex) :
    face x y ↔ OAI.HardSphere.Lattice.nearestStep (vertexEquiv x) (vertexEquiv y) := by
  change (∃ i : Fin 3, (intCoord x i - intCoord y i).natAbs = 1 ∧
    ∀ j, j ≠ i → x.coord j = y.coord j) ↔
      ∃ i : Fin 3, |intCoord x i - intCoord y i| = 1 ∧
        ∀ j, j ≠ i → x.coord j = y.coord j
  constructor
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, ?_, hrest⟩
    simpa only [Int.natCast_natAbs, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ℤ)) hi
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, ?_, hrest⟩
    exact Int.natCast_inj.mp (by
      simpa only [Int.natCast_natAbs, Nat.cast_one] using hi)

lemma avoidingReach_of_nnReach (C : Finset Vertex) {x y : Vertex}
    (h : nnReach (C : Set Vertex)ᶜ x y) :
    OAI.HardSphere.Lattice.avoidingReach (donorCells C) (vertexEquiv x) (vertexEquiv y) := by
  apply h.2.2.lift vertexEquiv
  intro a b hab
  exact ⟨fun ha => hab.1 ((mem_donorCells C a).mp ha),
    fun hb => hab.2.1 ((mem_donorCells C b).mp hb),
    (face_iff_nearestStep a b).mp hab.2.2⟩

lemma nnReach_of_avoidingReach (C : Finset Vertex) {x y : Vertex} (hx : x ∉ C)
    (h : OAI.HardSphere.Lattice.avoidingReach (donorCells C)
      (vertexEquiv x) (vertexEquiv y)) : nnReach (C : Set Vertex)ᶜ x y := by
  have hp : Relation.ReflTransGen
      (fun a b : Vertex => a ∈ (C : Set Vertex)ᶜ ∧
        b ∈ (C : Set Vertex)ᶜ ∧ face a b) x y := by
    have hm := h.lift (p := fun a b : Vertex => a ∈ (C : Set Vertex)ᶜ ∧
      b ∈ (C : Set Vertex)ᶜ ∧ face a b) vertexEquiv.symm (by
      intro a b hab
      refine ⟨fun ha => hab.1 ((mem_donorCells_symm C a).mp ha),
        fun hb => hab.2.1 ((mem_donorCells_symm C b).mp hb), ?_⟩
      apply (face_iff_nearestStep _ _).mpr
      simpa only [Equiv.apply_symm_apply] using hab.2.2)
    simpa only [Function.onFun, Equiv.symm_apply_apply] using hm
  refine ⟨hx, ?_, hp⟩
  induction hp with
  | refl => exact hx
  | tail _ hab _ => exact hab.2.1

lemma exterior_iff_donor (C : Finset Vertex) (x : Vertex) :
    x ∈ exterior C ↔ vertexEquiv x ∈ OAI.HardSphere.Lattice.exterior (donorCells C) := by
  constructor
  · rintro ⟨hx, hi⟩
    refine ⟨fun h => hx ((mem_donorCells C x).mp h), ?_⟩
    apply (hi.image vertexEquiv.injective.injOn).mono
    rintro _ ⟨y, hy, rfl⟩
    exact avoidingReach_of_nnReach C hy
  · rintro ⟨hx, hi⟩
    have hx' : x ∉ C := fun h => hx ((mem_donorCells C x).mpr h)
    refine ⟨hx', ?_⟩
    apply (hi.image vertexEquiv.symm.injective.injOn).mono
    rintro _ ⟨y, hy, rfl⟩
    apply nnReach_of_avoidingReach C hx'
    simpa only [Set.mem_ofPred_eq, Equiv.apply_symm_apply] using hy

lemma dist_le_one_iff_coord (x y : Vertex) :
    dist x y ≤ 1 ↔ ∀ i, |intCoord x i - intCoord y i| ≤ 1 := by
  change Finset.univ.sup (fun i => (intCoord x i - intCoord y i).natAbs) ≤ 1 ↔ _
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  simp only [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_one]

lemma dist_eq_zero_iff (x y : Vertex) : dist x y = 0 ↔ x = y := by
  change Finset.univ.sup (fun i => (intCoord x i - intCoord y i).natAbs) = (⊥ : ℕ) ↔ _
  rw [Finset.sup_eq_bot_iff]
  simp only [Finset.mem_univ, forall_true_left, Nat.bot_eq_zero,
    Int.natAbs_eq_zero, sub_eq_zero]
  exact ⟨fun h => vertexEquiv.injective (funext h), fun h => h ▸ fun _ => rfl⟩

lemma dist_eq_one_iff_starStep (x y : Vertex) :
    dist x y = 1 ↔ OAI.HardSphere.Lattice.starStep (vertexEquiv x) (vertexEquiv y) := by
  constructor
  · intro h
    refine ⟨?_, (dist_le_one_iff_coord x y).mp h.le⟩
    intro hxy
    have hzero := (dist_eq_zero_iff x y).mpr (vertexEquiv.injective hxy)
    omega
  · intro h
    have hle := (dist_le_one_iff_coord x y).mpr h.2
    have hne : dist x y ≠ 0 := fun hzero =>
      h.1 (congrArg vertexEquiv ((dist_eq_zero_iff x y).mp hzero))
    omega

lemma shell_iff_donor (C : Finset Vertex) (x : Vertex) :
    x ∈ shell C ↔ vertexEquiv x ∈ OAI.HardSphere.Lattice.exteriorShell (donorCells C) := by
  constructor
  · rintro ⟨hx, c, hc, hd⟩
    exact ⟨(exterior_iff_donor C x).mp hx, vertexEquiv c,
      (mem_donorCells C c).mpr hc,
      OAI.HardSphere.Lattice.starStep_symm ((dist_eq_one_iff_starStep x c).mp hd)⟩
  · rintro ⟨hx, c, hc, hstar⟩
    refine ⟨(exterior_iff_donor C x).mpr hx, vertexEquiv.symm c,
      (mem_donorCells_symm C c).mpr hc, ?_⟩
    apply (dist_eq_one_iff_starStep x (vertexEquiv.symm c)).mpr
    simpa only [Equiv.apply_symm_apply] using
      OAI.HardSphere.Lattice.starStep_symm hstar

lemma coordinateBox_iff_donor (C : Finset Vertex) (x : Vertex) :
    x ∈ coordinateBox C ↔
      vertexEquiv x ∈ OAI.HardSphere.Lattice.coordinateBox (donorCells C) := by
  constructor
  · intro hx i
    obtain ⟨⟨a, ha, hai⟩, ⟨b, hb, hbi⟩⟩ := hx i
    exact ⟨⟨vertexEquiv a, (mem_donorCells C a).mpr ha, hai⟩,
      ⟨vertexEquiv b, (mem_donorCells C b).mpr hb, hbi⟩⟩
  · intro hx i
    obtain ⟨⟨a, ha, hai⟩, ⟨b, hb, hbi⟩⟩ := hx i
    exact ⟨⟨vertexEquiv.symm a, (mem_donorCells_symm C a).mpr ha, hai⟩,
      ⟨vertexEquiv.symm b, (mem_donorCells_symm C b).mpr hb, hbi⟩⟩

lemma fill_subset_coordinateBox (C : Finset Vertex) : fill C ⊆ coordinateBox C := by
  intro x hx
  apply (coordinateBox_iff_donor C x).mpr
  apply OAI.HardSphere.Lattice.fill_subset_coordinateBox (donorCells C)
  intro he
  exact hx ((exterior_iff_donor C x).mpr he)

lemma shell_eq_donor_image (C : Finset Vertex) :
    shell C = vertexEquiv.symm '' OAI.HardSphere.Lattice.exteriorShell (donorCells C) := by
  ext x
  constructor
  · intro hx
    exact ⟨vertexEquiv x, (shell_iff_donor C x).mp hx, vertexEquiv.symm_apply_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    apply (shell_iff_donor C (vertexEquiv.symm y)).mpr
    simpa only [Equiv.apply_symm_apply] using hy

lemma shell_finite (C : Finset Vertex) : (shell C).Finite := by
  rw [shell_eq_donor_image]
  exact (OAI.HardSphere.Lattice.exteriorShell_finite (donorCells C)).image _

lemma shell_card_le (C : Finset Vertex) : (shell C).ncard ≤ 26 * C.card := by
  rw [shell_eq_donor_image, Set.ncard_image_of_injective _ vertexEquiv.symm.injective]
  simpa only [donorCells_card] using
    OAI.HardSphere.Lattice.exteriorShell_card_le (donorCells C)

theorem ShellBoundsStatement_holds : SFLean.Full.Routes.ShellBoundsStatement := by
  intro C _
  exact ⟨fill_subset_coordinateBox C, shell_finite C, shell_card_le C⟩

end SFLean.Full.W.RTW027
