module

public import SFLean.W.RTW074.InitialLift
public import SFLean.W.RTW074.SpliceInvariant

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem accepted_iterate_invariant {K : ℕ} (hK : 20 ≤ K) {B : Set (Cell K)}
    {ω : WindingSeed K} (hp : windingPass K B ω) (t : ℕ) :
    let V := (spliceStep (project K ⁻¹' B))^[t] (windingLift K ω)
    openWalk V ∧ V.head? = some (windingBase K ω 0) ∧
      V.getLast? = some (windingBase K ω K) ∧
      ∀ z ∈ V, project K z ∈ explored B (winding K ω) := by
  induction t with
  | zero =>
    have hspec := segment_spec K (windingBase K ω)
    exact ⟨hspec.1, hspec.2.1, hspec.2.2,
      fun z hz => Or.inl (windingLift_original_support (by omega) ω z hz)⟩
  | succ t ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    exact accepted_splice_invariant hK hp rfl (windingBase_project_end K ω)
      ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

theorem WindingComponentDependenceStatement_holds :
    SFLean.Full.Routes.WindingComponentDependenceStatement := by
  apply componentDependence_of_iterate_support
  intro K hK B ω hp t _
  exact (accepted_iterate_invariant hK hp t).2.2.2

end SFLean.Full.W.RTW074
