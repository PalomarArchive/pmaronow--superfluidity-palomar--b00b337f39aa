module

public import SFLean.Full.Magnetic.GraphNodes
public import OAI.Analysis.HardSphere.Geometry.AllowedProjection

@[expose] public section

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace SFLean.Full.W.MGX057
open SFLean.Full.Defs SFLean.Full.Magnetic

/-- A bounded sequence in the closed Dirichlet subspace has a lift of its scalar limit. -/
theorem N13WeakClosedGraphStatement_holds :
    SFLean.Full.Magnetic.N13WeakClosedGraphStatement := by
  intro hlinear p hp v u C hmem hbound hlim
  obtain ⟨⟨Q, hQ⟩, _⟩ := hlinear p hp
  have hclosed : IsClosed (Q : Set (Jet p)) := by
    rw [hQ]
    exact isClosed_closure
  let : CompleteSpace Q := hclosed.completeSpace_coe
  let A : Q →L[ℂ] Hilbert p :=
    (PiLp.proj (𝕜 := ℂ) 2
      (fun _ : Option (Paths.Direction p.N) => Hilbert p) none).comp Q.subtypeL
  let f : ℕ → Q := fun n => ⟨v n, by
    change v n ∈ (Q : Set (Jet p))
    rw [hQ]
    exact hmem n⟩
  obtain ⟨w, hw, he⟩ := OAI.HardSphere.exists_bounded_lift_of_tendsto A f
    (C := C) (fun n => hbound n) hlim
  refine ⟨w, ?_, he, hw⟩
  rw [← hQ]
  exact w.property

end SFLean.Full.W.MGX057
