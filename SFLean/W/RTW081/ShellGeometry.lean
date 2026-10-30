module

public import SFLean.W.RTW081.Components
public import OAI.Analysis.HardSphere.Geometry.RoundBox

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW081

def coordinateEquiv : Vertex ≃ OAI.HardSphere.Lattice.Vertex where
  toFun := fun x => intCoord x
  invFun := ofInt
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

theorem rtc_map {A D : Type*} {r : A → A → Prop} {s : D → D → Prop}
    (f : A → D) (hf : ∀ a b, r a b → s (f a) (f b)) {a b : A}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen s (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail (hf _ _ hab)

theorem face_dictionary (x y : Vertex) :
    face x y ↔ OAI.HardSphere.Lattice.nearestStep (coordinateEquiv x) (coordinateEquiv y) := by
  unfold face OAI.HardSphere.Lattice.nearestStep
  apply exists_congr
  intro i
  have h : (coordDist x y i = 1) ↔ |intCoord x i - intCoord y i| = 1 := by
    change (intCoord x i - intCoord y i).natAbs = 1 ↔ _
    rw [← Int.natCast_natAbs]
    omega
  exact and_congr h Iff.rfl

theorem star_dictionary (x y : Vertex) :
    rangeAdj 1 x y ↔ OAI.HardSphere.Lattice.starStep (coordinateEquiv x) (coordinateEquiv y) := by
  have hd : Routes.dist x y ≤ 1 ↔ ∀ i, |intCoord x i - intCoord y i| ≤ 1 := by
    change (Finset.univ.sup fun i => (intCoord x i - intCoord y i).natAbs) ≤ 1 ↔ _
    simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const]
    constructor <;> intro h i <;> have hi := h i
    · rw [← Int.natCast_natAbs]; omega
    · rw [← Int.natCast_natAbs] at hi; omega
  exact and_congr (not_congr coordinateEquiv.injective.eq_iff.symm) hd

def donorFinset (C : Set Vertex) (hC : C.Finite) : Finset OAI.HardSphere.Lattice.Vertex :=
  (hC.image coordinateEquiv).toFinset

theorem mem_donorFinset {C : Set Vertex} {hC : C.Finite} {x : Vertex} :
    coordinateEquiv x ∈ donorFinset C hC ↔ x ∈ C := by
  simp [donorFinset, coordinateEquiv.injective.eq_iff]

theorem avoiding_dictionary {C : Set Vertex} (hC : C.Finite) (x y : Vertex) :
    Relation.ReflTransGen (fun a b => a ∉ C ∧ b ∉ C ∧ face a b) x y ↔
      OAI.HardSphere.Lattice.avoidingReach (donorFinset C hC)
        (coordinateEquiv x) (coordinateEquiv y) := by
  constructor
  · exact rtc_map coordinateEquiv (fun a b h =>
      ⟨mem_donorFinset.not.mpr h.1, mem_donorFinset.not.mpr h.2.1,
        (face_dictionary a b).mp h.2.2⟩)
  · intro h
    have hh := rtc_map (s := fun a b => a ∉ C ∧ b ∉ C ∧ face a b)
      coordinateEquiv.symm (fun a b (h :
      OAI.HardSphere.Lattice.avoidingStep (donorFinset C hC) a b) =>
        show coordinateEquiv.symm a ∉ C ∧ coordinateEquiv.symm b ∉ C ∧
          face (coordinateEquiv.symm a) (coordinateEquiv.symm b) from by
        refine ⟨?_, ?_, ?_⟩
        · simpa only [coordinateEquiv.apply_symm_apply] using
            (mem_donorFinset (x := coordinateEquiv.symm a)).not.mp h.1
        · simpa only [coordinateEquiv.apply_symm_apply] using
            (mem_donorFinset (x := coordinateEquiv.symm b)).not.mp h.2.1
        · simpa only [face_dictionary, coordinateEquiv.apply_symm_apply] using h.2.2) h
    simpa only [Equiv.symm_apply_apply] using hh

theorem nn_avoiding_dictionary {C : Set Vertex} (hC : C.Finite) {x y : Vertex}
    (hx : x ∉ C) : nnReach Cᶜ x y ↔ OAI.HardSphere.Lattice.avoidingReach
      (donorFinset C hC) (coordinateEquiv x) (coordinateEquiv y) := by
  constructor
  · intro h
    exact (avoiding_dictionary hC x y).mp h.2.2
  · intro h
    have hh := (avoiding_dictionary hC x y).mpr h
    refine ⟨hx, ?_, hh⟩
    induction hh with
    | refl => exact hx
    | tail _ hab _ => exact hab.2.1

theorem exterior_dictionary {C : Set Vertex} (hC : C.Finite) (x : Vertex) :
    x ∈ exterior C ↔ coordinateEquiv x ∈ OAI.HardSphere.Lattice.exterior (donorFinset C hC) := by
  simp only [exterior, OAI.HardSphere.Lattice.exterior, Set.mem_setOf_eq,
    mem_donorFinset]
  apply and_congr_right
  intro hx
  have hs : {y | OAI.HardSphere.Lattice.avoidingReach (donorFinset C hC)
      (coordinateEquiv x) y} = coordinateEquiv '' {y | nnReach Cᶜ x y} := by
    ext y
    obtain ⟨z, rfl⟩ := coordinateEquiv.surjective y
    simp only [Set.mem_setOf_eq, Set.mem_image, coordinateEquiv.injective.eq_iff,
      exists_eq_right, nn_avoiding_dictionary hC hx]
  rw [hs, Set.infinite_image_iff coordinateEquiv.injective.injOn]

theorem shell_dictionary {C : Set Vertex} (hC : C.Finite) (x : Vertex) :
    x ∈ shell C ↔ coordinateEquiv x ∈ OAI.HardSphere.Lattice.exteriorShell (donorFinset C hC) := by
  simp only [shell, OAI.HardSphere.Lattice.exteriorShell, Set.mem_setOf_eq,
    ← exterior_dictionary hC]
  apply and_congr_right
  intro hx
  constructor
  · rintro ⟨y, hy, hd⟩
    refine ⟨coordinateEquiv y, mem_donorFinset.mpr hy, (star_dictionary y x).mp ?_⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hx.1 hy
    · rw [dist_symm]
      exact hd.le
  · rintro ⟨y, hy, hd⟩
    obtain ⟨z, rfl⟩ := coordinateEquiv.surjective y
    have hz := mem_donorFinset.mp hy
    have hstar := (star_dictionary z x).mpr hd
    refine ⟨z, hz, ?_⟩
    have hle : Routes.dist x z ≤ 1 := by rw [dist_symm]; exact hstar.2
    have hne : Routes.dist x z ≠ 0 := by
      intro he
      have hi : ∀ i, intCoord x i = intCoord z i := by
        intro i
        have h := Finset.le_sup (f := coordDist x z) (Finset.mem_univ i)
        change (intCoord x i - intCoord z i).natAbs ≤ Routes.dist x z at h
        rw [he] at h
        omega
      exact hstar.1 (coordinateEquiv.injective (funext fun i => (hi i).symm))
    omega

theorem shell_finite {C : Set Vertex} (hC : C.Finite) : (shell C).Finite := by
  have hh := (OAI.HardSphere.Lattice.exteriorShell_finite (donorFinset C hC)).preimage
    coordinateEquiv.injective.injOn
  exact hh.subset fun x hx => (shell_dictionary hC x).mp hx

theorem shell_nnReach {C : Set Vertex} (hC : C.Finite) (hc : connected 1 C)
    {a b : Vertex} (ha : a ∈ shell C) (hb : b ∈ shell C) : nnReach (shell C) a b := by
  have hd : OAI.HardSphere.Lattice.starConnected (donorFinset C hC : Set _) := by
    intro x hx y hy
    obtain ⟨u, rfl⟩ := coordinateEquiv.surjective x
    obtain ⟨v, rfl⟩ := coordinateEquiv.surjective y
    exact rtc_map coordinateEquiv (fun p q h =>
      ⟨mem_donorFinset.mpr h.1, mem_donorFinset.mpr h.2.1,
        (star_dictionary p q).mp h.2.2⟩)
      (hc.2 u (mem_donorFinset.mp hx) v (mem_donorFinset.mp hy)).2.2
  have hp := OAI.HardSphere.Lattice.exteriorShell_NNConnected (donorFinset C hC) hd
    _ ((shell_dictionary hC a).mp ha) _ ((shell_dictionary hC b).mp hb)
  refine ⟨ha, hb, ?_⟩
  have hh := rtc_map (s := fun p q => p ∈ shell C ∧ q ∈ shell C ∧ face p q)
    coordinateEquiv.symm (fun p q (h :
      p ∈ OAI.HardSphere.Lattice.exteriorShell (donorFinset C hC) ∧
      q ∈ OAI.HardSphere.Lattice.exteriorShell (donorFinset C hC) ∧
      OAI.HardSphere.Lattice.nearestStep p q) =>
    show coordinateEquiv.symm p ∈ shell C ∧ coordinateEquiv.symm q ∈ shell C ∧
      face (coordinateEquiv.symm p) (coordinateEquiv.symm q) from by
      simpa only [shell_dictionary hC, face_dictionary, coordinateEquiv.apply_symm_apply] using h) hp
  simpa only [Equiv.symm_apply_apply] using hh

end SFLean.Full.W.RTW081
