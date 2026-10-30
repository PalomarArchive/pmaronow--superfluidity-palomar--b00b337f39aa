module

public import SFLean.W.RTW074.LatticeTransport
public import SFLean.W.RTW074.Locality

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem small_lift_finite {K : ℕ} (hK : 3 ≤ K) {C : Set (Cell K)}
    (hC : C.Finite) (hcard : C.ncard < K) (x : Vertex) :
    (component 1 (project K ⁻¹' C) x).Finite := by
  let S : Finset (OAI.HardSphere.Lattice.DiscreteTorus K) := hC.toFinset.image Cell.coord
  have hScard : S.card < K := by
    calc
      S.card ≤ hC.toFinset.card := Finset.card_image_le
      _ = C.ncard := (Set.ncard_eq_toFinset_card C hC).symm
      _ < K := hcard
  have hnz : NeZero K := ⟨by omega⟩
  obtain ⟨f, hf, hedge⟩ := @OAI.HardSphere.Lattice.small_set_lift K hnz S 1 (by simpa using hScard)
  have hmem : ∀ z : Vertex, project K z ∈ C →
      OAI.HardSphere.Lattice.torusProjection K (vertexEquiv z) ∈ S := by
    intro z hz
    exact Finset.mem_image.mpr ⟨project K z, hC.mem_toFinset.mpr hz, rfl⟩
  let F : Finset Vertex := S.image fun u =>
    ofInt (f u + (vertexEquiv x - f (OAI.HardSphere.Lattice.torusProjection K (vertexEquiv x))))
  apply F.finite_toSet.subset
  intro y hy
  have hreach : OAI.HardSphere.Lattice.torusProjection K (vertexEquiv y) ∈ S ∧
      OAI.HardSphere.Lattice.periodicLift K 1 S (vertexEquiv x) (vertexEquiv y) := by
    refine ⟨hmem y hy.2.1, hmem y hy.2.1, ?_⟩
    exact Relation.ReflTransGen.lift
      (p := fun a b : OAI.HardSphere.Lattice.Vertex =>
        OAI.HardSphere.Lattice.torusProjection K a ∈ S ∧
        OAI.HardSphere.Lattice.torusProjection K b ∈ S ∧
        OAI.HardSphere.Lattice.rangeStep 1 a b) vertexEquiv
      (fun a b (h : project K a ∈ C ∧ project K b ∈ C ∧ rangeAdj 1 a b) =>
        ⟨hmem a h.1, hmem b h.2.1, rangeAdj_transport.mp h.2.2⟩) x y hy.2.2
  have hoff := OAI.HardSphere.Lattice.lift_offset_reach (by omega : 2 * 1 < K)
    S f hf hedge hreach.2
  apply Finset.mem_image.mpr
  refine ⟨OAI.HardSphere.Lattice.torusProjection K (vertexEquiv y), hreach.1, ?_⟩
  apply vertexEquiv.injective
  change f (OAI.HardSphere.Lattice.torusProjection K (vertexEquiv y)) +
    (vertexEquiv x - f (OAI.HardSphere.Lattice.torusProjection K (vertexEquiv x))) =
      vertexEquiv y
  rw [← hoff]
  abel

theorem accepted_lift_finite {K : ℕ} (hK : 20 ≤ K) {B : Set (Cell K)}
    {ω : WindingSeed K} (hp : windingPass K B ω) {x : Vertex}
    (hx : project K x ∈ explored B (winding K ω)) (hxB : project K x ∈ B) :
    (component 1 (project K ⁻¹' B) x).Finite := by
  obtain ⟨C, hC, hxC⟩ := explored_bad_component hx hxB
  have hsize := hp.1 C hC
  have hcomp : component 1 B (project K x) = C :=
    component_eq_of_isComponent (met_isComponent hC) hxC
  rw [← lifted_component_restrict (by omega : 3 ≤ K) B hxB, hcomp]
  exact small_lift_finite (by omega) hsize.1
    (hsize.2.trans_le (Nat.div_le_self K 20)) x

end SFLean.Full.W.RTW074
