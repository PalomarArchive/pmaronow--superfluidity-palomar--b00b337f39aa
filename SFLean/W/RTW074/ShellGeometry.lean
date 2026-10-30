module

public import SFLean.W.RTW074.FiniteLifts

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem integer_dist_zero_iff {x y : Vertex} :
    SFLean.Full.Routes.dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hb := integer_dist_le_iff.mp h.le
    apply vertexEquiv.injective
    funext i
    have hi := hb i
    change intCoord x i = intCoord y i
    have hi' := abs_le.mp hi
    omega
  · rintro rfl
    apply Nat.eq_zero_of_le_zero
    exact integer_dist_le_iff.mpr (by intro i; simp)

theorem shell_transport (C : Finset Vertex) {x : Vertex} :
    x ∈ shell (C : Set Vertex) ↔
      vertexEquiv x ∈ OAI.HardSphere.Lattice.exteriorShell (C.image vertexEquiv) := by
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    refine ⟨(exterior_transport C).mp hx, vertexEquiv y,
      Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
    have hne : y ≠ x := fun he => hx.1 (he ▸ hy)
    exact rangeAdj_transport.mp ⟨hne, by rw [dist_symm]; exact hxy.le⟩
  · rintro ⟨hx, y, hy, hxy⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hx' := (exterior_transport C).mpr hx
    have hstep : rangeAdj 1 z x := rangeAdj_transport.mpr hxy
    refine ⟨hx', z, hz, ?_⟩
    have hpos : SFLean.Full.Routes.dist z x ≠ 0 :=
      fun he => hstep.1 (integer_dist_zero_iff.mp he)
    rw [dist_symm]
    exact Nat.le_antisymm hstep.2 (Nat.pos_of_ne_zero hpos)

theorem shell_finite {D : Set Vertex} (hD : D.Finite) : (shell D).Finite := by
  let C := hD.toFinset
  have heq : ofInt ⁻¹' shell D =
      OAI.HardSphere.Lattice.exteriorShell (C.image vertexEquiv) := by
    ext x
    rw [← hD.coe_toFinset]
    exact shell_transport C (x := ofInt x)
  have hf := OAI.HardSphere.Lattice.exteriorShell_finite (C.image vertexEquiv)
  have himg : vertexEquiv '' shell D ⊆ ofInt ⁻¹' shell D := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  exact ((heq ▸ hf).subset himg).of_finite_image vertexEquiv.injective.injOn

theorem connected_transport {C : Finset Vertex} (hC : connected 1 (C : Set Vertex)) :
    OAI.HardSphere.Lattice.starConnected (C.image vertexEquiv : Set
      OAI.HardSphere.Lattice.Vertex) := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hp := (hC.2 a ha b hb).2.2
  exact Relation.ReflTransGen.lift
    (p := fun u v : OAI.HardSphere.Lattice.Vertex =>
      u ∈ C.image vertexEquiv ∧ v ∈ C.image vertexEquiv ∧ OAI.HardSphere.Lattice.starStep u v)
    vertexEquiv
    (fun u v (h : u ∈ C ∧ v ∈ C ∧ rangeAdj 1 u v) =>
      ⟨Finset.mem_image.mpr ⟨u, h.1, rfl⟩, Finset.mem_image.mpr ⟨v, h.2.1, rfl⟩,
        rangeAdj_transport.mp h.2.2⟩) a b hp

theorem shell_connected {D : Set Vertex} (hD : D.Finite) (hc : connected 1 D)
    {x y : Vertex} (hx : x ∈ shell D) (hy : y ∈ shell D) : nnReach (shell D) x y := by
  let C := hD.toFinset
  have hC : (C : Set Vertex) = D := hD.coe_toFinset
  have hs : ofInt ⁻¹' shell D =
      OAI.HardSphere.Lattice.exteriorShell (C.image vertexEquiv) := by
    ext z
    rw [← hC]
    exact shell_transport C (x := ofInt z)
  have hx' := (shell_transport C).mp (hC ▸ hx)
  have hy' := (shell_transport C).mp (hC ▸ hy)
  have hp := OAI.HardSphere.Lattice.exteriorShell_NNConnected
    (C.image vertexEquiv) (connected_transport (hC ▸ hc))
    (vertexEquiv x) hx' (vertexEquiv y) hy'
  apply nnReach_transport.mpr
  refine ⟨hx, hy, ?_⟩
  rw [hs]
  exact hp

theorem component_connected {K : ℕ} {r : ℕ} {B : Set (Cell K)} {a : Cell K}
    (ha : a ∈ B) : connected r (component r B a) := by
  refine ⟨⟨a, component_self ha⟩, ?_⟩
  intro x hx y hy
  have hp := (reaches_symm hx).2.2.trans hy.2.2
  refine ⟨hx, hy, ?_⟩
  have hstep : ∀ z, Relation.ReflTransGen
      (fun u v => u ∈ B ∧ v ∈ B ∧ rangeAdj r u v) x z →
      z ∈ component r B a ∧ Relation.ReflTransGen
        (fun u v => u ∈ component r B a ∧ v ∈ component r B a ∧ rangeAdj r u v) x z := by
    intro z h
    induction h with
    | refl => exact ⟨hx, .refl⟩
    | tail _ huv ih =>
      have hv := component_closed ih.1 huv.2.1 huv.2.2
      exact ⟨hv, ih.2.tail ⟨ih.1, hv, huv.2.2⟩⟩
  exact (hstep y hp).2

end SFLean.Full.W.RTW074
