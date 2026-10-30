module

public import SFLean.W.RTW071.Dictionary

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW071

theorem mem_lattice_image (C : Finset Vertex) (x : Vertex) :
    toLattice x ∈ C.image toLattice ↔ x ∈ C := by
  simp only [Finset.mem_image, toLattice_injective.eq_iff, exists_eq_right]

theorem mem_lattice_image_ofInt (C : Finset Vertex) (x : Fin 3 → ℤ) :
    x ∈ C.image toLattice ↔ ofInt x ∈ C := by
  exact mem_lattice_image C (ofInt x)

theorem avoiding_endpoint (C : Finset OAI.HardSphere.Lattice.Vertex)
    {x y : OAI.HardSphere.Lattice.Vertex} (hx : x ∉ C)
    (h : OAI.HardSphere.Lattice.avoidingReach C x y) : y ∉ C := by
  induction h with
  | refl => exact hx
  | tail _ h _ => exact h.2.1

theorem nnReach_complement_dictionary (C : Finset Vertex) (x y : Vertex) :
    nnReach (C : Set Vertex)ᶜ x y ↔ x ∉ C ∧ y ∉ C ∧
      OAI.HardSphere.Lattice.avoidingReach (C.image toLattice) (toLattice x) (toLattice y) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    exact h.2.2.lift toLattice fun u v huv =>
      ⟨fun hu => huv.1 ((mem_lattice_image C u).mp hu),
        fun hv => huv.2.1 ((mem_lattice_image C v).mp hv),
        (integer_face u v).mp huv.2.2⟩
  · rintro ⟨hx, hy, h⟩
    refine ⟨hx, hy, ?_⟩
    have hm : Relation.ReflTransGen
        (fun u v => u ∉ (C : Set Vertex) ∧ v ∉ (C : Set Vertex) ∧ face u v)
        (ofInt (toLattice x)) (ofInt (toLattice y)) := h.lift ofInt fun u v huv =>
      show ofInt u ∉ (C : Set Vertex) ∧ ofInt v ∉ (C : Set Vertex) ∧
        face (ofInt u) (ofInt v) from
      ⟨fun hu => huv.1 ((mem_lattice_image_ofInt C u).mpr hu),
        fun hv => huv.2.1 ((mem_lattice_image_ofInt C v).mpr hv),
        (integer_face _ _).mpr huv.2.2⟩
    exact hm

theorem exterior_dictionary (C : Finset Vertex) (x : Vertex) :
    x ∈ exterior (C : Set Vertex) ↔
      toLattice x ∈ OAI.HardSphere.Lattice.exterior (C.image toLattice) := by
  constructor
  · rintro ⟨hx, hi⟩
    refine ⟨fun h => hx ((mem_lattice_image C x).mp h), ?_⟩
    apply (hi.image toLattice_injective.injOn).mono
    rintro _ ⟨y, hy, rfl⟩
    exact ((nnReach_complement_dictionary C x y).mp hy).2.2
  · rintro ⟨hx, hi⟩
    have hxC : x ∉ C := fun h => hx ((mem_lattice_image C x).mpr h)
    refine ⟨hxC, ?_⟩
    have hp : (toLattice ⁻¹' {y |
        OAI.HardSphere.Lattice.avoidingReach (C.image toLattice) (toLattice x) y}).Infinite :=
      hi.preimage fun y _ => ⟨ofInt y, rfl⟩
    apply hp.mono
    intro y hy
    apply (nnReach_complement_dictionary C x y).mpr
    refine ⟨hxC, ?_, hy⟩
    exact fun h => avoiding_endpoint (C.image toLattice) hx hy
      ((mem_lattice_image C y).mpr h)

theorem shell_dictionary (C : Finset Vertex) (x : Vertex) :
    x ∈ shell (C : Set Vertex) ↔
      toLattice x ∈ OAI.HardSphere.Lattice.exteriorShell (C.image toLattice) := by
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    refine ⟨(exterior_dictionary C x).mp hx,
      toLattice y, (mem_lattice_image C y).mpr hy, ?_⟩
    apply (integer_rangeAdj 1 y x).mp
    apply (integer_dist_one y x).mp
    rwa [dist_symm]
  · rintro ⟨hx, y, hy, hxy⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨(exterior_dictionary C x).mpr hx, z, hz, ?_⟩
    rw [dist_symm]
    exact (integer_dist_one z x).mpr ((integer_rangeAdj 1 z x).mpr hxy)

theorem shell_finite {C : Set Vertex} (hC : C.Finite) : (shell C).Finite := by
  have he : shell C = toLattice ⁻¹'
      OAI.HardSphere.Lattice.exteriorShell (hC.toFinset.image toLattice) := by
    ext x
    simpa only [hC.coe_toFinset, Set.mem_preimage] using shell_dictionary hC.toFinset x
  rw [he]
  exact Set.Finite.preimage toLattice_injective.injOn
    (OAI.HardSphere.Lattice.exteriorShell_finite _)

theorem shell_nnReach {C : Set Vertex} (hC : C.Finite) (hc : connected 1 C)
    {x y : Vertex} (hx : x ∈ shell C) (hy : y ∈ shell C) : nnReach (shell C) x y := by
  let F := hC.toFinset.image toLattice
  have hconn : OAI.HardSphere.Lattice.starConnected (F : Set (Fin 3 → ℤ)) := by
    intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hr := (hc.2 a (hC.mem_toFinset.mp ha) b (hC.mem_toFinset.mp hb)).2.2
    exact hr.lift toLattice fun c d hcd =>
      ⟨Finset.mem_image.mpr ⟨c, hC.mem_toFinset.mpr hcd.1, rfl⟩,
        Finset.mem_image.mpr ⟨d, hC.mem_toFinset.mpr hcd.2.1, rfl⟩,
        (integer_rangeAdj 1 c d).mp hcd.2.2⟩
  have hs (z : Vertex) : z ∈ shell C ↔
      toLattice z ∈ OAI.HardSphere.Lattice.exteriorShell F := by
    simpa only [hC.coe_toFinset] using shell_dictionary hC.toFinset z
  have hr := OAI.HardSphere.Lattice.exteriorShell_NNConnected F hconn
    (toLattice x) ((hs x).mp hx) (toLattice y) ((hs y).mp hy)
  refine ⟨hx, hy, ?_⟩
  have hm : Relation.ReflTransGen
      (fun u v => u ∈ shell C ∧ v ∈ shell C ∧ face u v)
      (ofInt (toLattice x)) (ofInt (toLattice y)) := hr.lift ofInt fun u v huv =>
    show ofInt u ∈ shell C ∧ ofInt v ∈ shell C ∧ face (ofInt u) (ofInt v) from
    ⟨(hs (ofInt u)).mpr huv.1, (hs (ofInt v)).mpr huv.2.1,
      (integer_face _ _).mpr huv.2.2⟩
  exact hm

theorem nnReach_refl {B : Set Vertex} {x : Vertex} (hx : x ∈ B) : nnReach B x x :=
  ⟨hx, hx, .refl⟩

theorem nnReach_trans {B : Set Vertex} {x y z : Vertex}
    (hxy : nnReach B x y) (hyz : nnReach B y z) : nnReach B x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem nnReach_symm {B : Set Vertex} {x y : Vertex} (hxy : nnReach B x y) :
    nnReach B y x := by
  rcases hxy with ⟨hx, hy, h⟩
  refine ⟨hy, hx, ?_⟩
  clear hx hy
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => exact .refl
  | single h =>
    exact .single ⟨h.2.1, h.1, (integer_face _ _).mpr
      (OAI.HardSphere.Lattice.nearestStep_symm ((integer_face _ _).mp h.2.2))⟩
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

theorem exterior_of_nnReach {C : Set Vertex} {x y : Vertex}
    (hx : x ∈ exterior C) (hxy : nnReach Cᶜ x y) : y ∈ exterior C := by
  refine ⟨hxy.2.1, hx.2.mono ?_⟩
  intro z hz
  exact nnReach_trans (nnReach_symm hxy) hz

end SFLean.Full.W.RTW071
