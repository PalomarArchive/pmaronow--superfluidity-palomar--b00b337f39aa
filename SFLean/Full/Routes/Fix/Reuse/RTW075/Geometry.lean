module

-- Reused proof work from RTW075.
public import SFLean.Full.Routes.RouterNodes
public import OAI.Analysis.HardSphere.Geometry.RoundBox

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.Routes.Fix.Reuse.RTW075
open SFLean.Full.Routes

def vertexEquiv : Vertex ≃ OAI.HardSphere.Lattice.Vertex where
  toFun := fun x => x.coord
  invFun := fun x => (⟨x⟩ : Vertex)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem face_dictionary (x y : Vertex) :
    face x y ↔ OAI.HardSphere.Lattice.nearestStep (vertexEquiv x) (vertexEquiv y) := by
  change (∃ i, (intCoord x i - intCoord y i).natAbs = 1 ∧
    ∀ j, j ≠ i → intCoord x j = intCoord y j) ↔
    ∃ i, |intCoord x i - intCoord y i| = 1 ∧ ∀ j, j ≠ i → intCoord x j = intCoord y j
  simp only [← Int.natCast_natAbs]
  norm_cast

theorem dist_le_dictionary (x y : Vertex) (r : ℕ) :
    SFLean.Full.Routes.dist x y ≤ r ↔ ∀ i, |intCoord x i - intCoord y i| ≤ (r : ℤ) := by
  simp only [SFLean.Full.Routes.dist, Finset.sup_le_iff, Finset.mem_univ,
    forall_true_left, coordDist]
  constructor <;> intro h i
  · rw [← Int.natCast_natAbs]
    exact_mod_cast h i
  · have hi := h i
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi

theorem adjacent_dictionary (x y : Vertex) :
    rangeAdj 1 x y ↔ OAI.HardSphere.Lattice.starStep (vertexEquiv x) (vertexEquiv y) := by
  simp only [rangeAdj, OAI.HardSphere.Lattice.starStep, dist_le_dictionary]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨fun he => hne (vertexEquiv.injective he), h⟩
  · rintro ⟨hne, h⟩
    exact ⟨fun he => hne (congrArg vertexEquiv he), h⟩

def donorSet (C : Set Vertex) : Set OAI.HardSphere.Lattice.Vertex :=
  vertexEquiv.symm ⁻¹' C

theorem donorSet_image (C : Set Vertex) : donorSet C = vertexEquiv '' C := by
  ext y
  constructor
  · intro hy
    exact ⟨vertexEquiv.symm y, hy, vertexEquiv.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

theorem nn_chain_dictionary (C : Set Vertex) (x y : Vertex) :
    Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ face a b) x y ↔
      OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.nearestStep
        (donorSet C) (vertexEquiv x) (vertexEquiv y) := by
  constructor
  · intro h
    exact h.lift vertexEquiv (fun _ _ h => ⟨h.1, h.2.1, (face_dictionary _ _).mp h.2.2⟩)
  · intro h
    have hh : Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ face a b)
        (vertexEquiv.symm (vertexEquiv x)) (vertexEquiv.symm (vertexEquiv y)) :=
      h.lift vertexEquiv.symm (fun _ _ h =>
      ⟨h.1, h.2.1, (face_dictionary _ _).mpr h.2.2⟩)
    exact hh

theorem star_chain_dictionary (C : Set Vertex) (x y : Vertex) :
    Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ rangeAdj 1 a b) x y ↔
      OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep
        (donorSet C) (vertexEquiv x) (vertexEquiv y) := by
  constructor
  · intro h
    exact h.lift vertexEquiv (fun _ _ h =>
      ⟨h.1, h.2.1, (adjacent_dictionary _ _).mp h.2.2⟩)
  · intro h
    have hh : Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ rangeAdj 1 a b)
        (vertexEquiv.symm (vertexEquiv x)) (vertexEquiv.symm (vertexEquiv y)) :=
      h.lift vertexEquiv.symm (fun _ _ h =>
      ⟨h.1, h.2.1, (adjacent_dictionary _ _).mpr h.2.2⟩)
    exact hh

theorem nn_reach_dictionary (C : Set Vertex) {x y : Vertex} (hx : x ∈ C) :
    nnReach C x y ↔ OAI.HardSphere.Lattice.withinReach
      OAI.HardSphere.Lattice.nearestStep (donorSet C) (vertexEquiv x) (vertexEquiv y) := by
  constructor
  · exact fun h => (nn_chain_dictionary C x y).mp h.2.2
  · intro h
    exact ⟨hx, OAI.HardSphere.Lattice.withinReach_end hx h,
      (nn_chain_dictionary C x y).mpr h⟩

theorem exterior_dictionary (C : Set Vertex) (F : Finset OAI.HardSphere.Lattice.Vertex)
    (hF : donorSet C = F) (x : Vertex) :
    x ∈ exterior C ↔ vertexEquiv x ∈ OAI.HardSphere.Lattice.exterior F := by
  have hc : donorSet Cᶜ = (↑F)ᶜ := congrArg Set.compl hF
  have hm : x ∉ C ↔ vertexEquiv x ∉ F := by
    change x ∉ C ↔ vertexEquiv x ∉ (↑F : Set _)
    rw [← hF]
    rfl
  change (x ∉ C ∧ _) ↔ (vertexEquiv x ∉ F ∧ _)
  rw [hm]
  apply and_congr_right
  intro hx
  have hxC : x ∈ Cᶜ := hm.mpr hx
  have he : vertexEquiv '' {y | nnReach Cᶜ x y} =
      {y | OAI.HardSphere.Lattice.avoidingReach F (vertexEquiv x) y} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hh := (nn_reach_dictionary Cᶜ hxC).mp hz
      rw [hc] at hh
      exact hh
    · intro hy
      refine ⟨vertexEquiv.symm y, ?_, vertexEquiv.apply_symm_apply y⟩
      apply (nn_reach_dictionary Cᶜ hxC).mpr
      rw [hc]
      exact hy
  rw [← he]
  exact (Set.infinite_image_iff vertexEquiv.injective.injOn).symm

theorem dist_zero_iff (x y : Vertex) : SFLean.Full.Routes.dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    apply vertexEquiv.injective
    funext i
    have hi := (dist_le_dictionary x y 0).mp h.le i
    have he : intCoord x i = intCoord y i :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))
    exact he
  · rintro rfl
    exact Nat.eq_zero_of_le_zero ((dist_le_dictionary x x 0).mpr (by simp))

theorem dist_one_dictionary (x y : Vertex) : SFLean.Full.Routes.dist x y = 1 ↔
    OAI.HardSphere.Lattice.starStep (vertexEquiv x) (vertexEquiv y) := by
  rw [← adjacent_dictionary]
  constructor
  · intro h
    refine ⟨?_, h.le⟩
    intro he
    have hh := (dist_zero_iff x y).mpr he
    omega
  · rintro ⟨hne, hle⟩
    have hn : SFLean.Full.Routes.dist x y ≠ 0 := mt (dist_zero_iff x y).mp hne
    omega

theorem shell_dictionary (C : Set Vertex) (F : Finset OAI.HardSphere.Lattice.Vertex)
    (hF : donorSet C = F) (x : Vertex) :
    x ∈ shell C ↔ vertexEquiv x ∈ OAI.HardSphere.Lattice.exteriorShell F := by
  constructor
  · rintro ⟨hx, y, hy, hd⟩
    refine ⟨(exterior_dictionary C F hF x).mp hx, vertexEquiv y, ?_, ?_⟩
    · change vertexEquiv y ∈ (↑F : Set _)
      rw [← hF]
      exact hy
    · exact OAI.HardSphere.Lattice.starStep_symm ((dist_one_dictionary x y).mp hd)
  · rintro ⟨hx, y, hy, hd⟩
    refine ⟨(exterior_dictionary C F hF x).mpr hx, vertexEquiv.symm y, ?_, ?_⟩
    · change y ∈ donorSet C
      rw [hF]
      exact hy
    · apply (dist_one_dictionary x _).mpr
      exact OAI.HardSphere.Lattice.starStep_symm hd

theorem donor_connected {C : Set Vertex} (hC : connected 1 C) :
    OAI.HardSphere.Lattice.starConnected (donorSet C) := by
  intro x hx y hy
  exact (star_chain_dictionary C _ _).mp (hC.2 _ hx _ hy).2.2

theorem shell_finite {C : Set Vertex} (hC : C.Finite) : (shell C).Finite := by
  let F := (hC.image vertexEquiv).toFinset
  have hF : donorSet C = F := (donorSet_image C).trans (hC.image vertexEquiv).coe_toFinset.symm
  have he : shell C = vertexEquiv ⁻¹' OAI.HardSphere.Lattice.exteriorShell F :=
    Set.ext (shell_dictionary C F hF)
  rw [he]
  exact (OAI.HardSphere.Lattice.exteriorShell_finite F).preimage vertexEquiv.injective.injOn

theorem shell_connected {C : Set Vertex} (hC : C.Finite) (hc : connected 1 C)
    {x y : Vertex} (hx : x ∈ shell C) (hy : y ∈ shell C) : nnReach (shell C) x y := by
  let F := (hC.image vertexEquiv).toFinset
  have hF : donorSet C = F := (donorSet_image C).trans (hC.image vertexEquiv).coe_toFinset.symm
  have hconn : OAI.HardSphere.Lattice.starConnected (↑F) := hF ▸ donor_connected hc
  have hreach := OAI.HardSphere.Lattice.exteriorShell_NNConnected F hconn
    (vertexEquiv x) ((shell_dictionary C F hF x).mp hx)
    (vertexEquiv y) ((shell_dictionary C F hF y).mp hy)
  apply (nn_reach_dictionary (shell C) hx).mpr
  have he : donorSet (shell C) = OAI.HardSphere.Lattice.exteriorShell F := by
    ext z
    exact shell_dictionary C F hF (vertexEquiv.symm z)
  rw [he]
  exact hreach

theorem component_mem_self {B : Set Vertex} {x : Vertex} (hx : x ∈ B) :
    x ∈ component 1 B x := ⟨hx, hx, .refl⟩

theorem component_subset {B : Set Vertex} {x : Vertex} : component 1 B x ⊆ B :=
  fun _ h => h.2.1

theorem component_connected {B : Set Vertex} {x : Vertex} (hx : x ∈ B) :
    connected 1 (component 1 B x) := by
  refine ⟨⟨x, component_mem_self hx⟩, ?_⟩
  intro u hu v hv
  refine ⟨hu, hv, ?_⟩
  have hux : Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ rangeAdj 1 a b) u x := by
    apply (star_chain_dictionary B u x).mpr
    exact OAI.HardSphere.Lattice.withinReach_symm
      (fun _ _ => OAI.HardSphere.Lattice.starStep_symm)
      ((star_chain_dictionary B x u).mp hu.2.2)
  have h := hux.trans hv.2.2
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    have hb : b ∈ component 1 B x := ⟨hx, hbc.1, hu.2.2.trans hab⟩
    have hc : c ∈ component 1 B x := ⟨hx, hbc.2.1, (hu.2.2.trans hab).tail hbc⟩
    exact (ih hb).tail ⟨hb, hc, hbc.2.2⟩

theorem shell_good {B : Set Vertex} {x : Vertex} (hx : x ∈ B) :
    shell (component 1 B x) ⊆ Bᶜ := by
  rintro y ⟨hy, z, hz, hd⟩ hyB
  have hyz : rangeAdj 1 z y := (adjacent_dictionary z y).mpr
    (OAI.HardSphere.Lattice.starStep_symm ((dist_one_dictionary y z).mp hd))
  exact hy.1 ⟨hx, hyB, hz.2.2.tail ⟨hz.2.1, hyB, hyz⟩⟩

theorem exterior_of_chain {C : Set Vertex} (hC : C.Finite) {x y : Vertex}
    (hx : x ∈ exterior C) (h : nnReach Cᶜ x y) : y ∈ exterior C := by
  let F := (hC.image vertexEquiv).toFinset
  have hF : donorSet C = F := (donorSet_image C).trans (hC.image vertexEquiv).coe_toFinset.symm
  apply (exterior_dictionary C F hF y).mpr
  apply OAI.HardSphere.Lattice.exterior_of_reach F
    ((exterior_dictionary C F hF x).mp hx)
  have hh := (nn_chain_dictionary Cᶜ x y).mp h.2.2
  have he : donorSet Cᶜ = (↑F)ᶜ := congrArg Set.compl hF
  rw [he] at hh
  exact hh


end SFLean.Full.Routes.Fix.Reuse.RTW075
