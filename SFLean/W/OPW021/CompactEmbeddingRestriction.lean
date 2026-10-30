module

public import SFLean.Full.Operators.Foundation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SFLean.Full.W.OPW021

/-- Restrict the compact scalar map along the continuous submodule inclusion. -/
theorem CompactEmbeddingRestrictionStatement_holds
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    SFLean.Full.Operators.CompactEmbeddingRestrictionStatement (H := H) (ι := ι) := by
  intro D E hD _ hDE hE
  rcases hD with ⟨P, hP⟩
  rcases hE with ⟨Q, hQ, hcompact⟩
  let inclusion : P →L[ℂ] Q := P.subtypeL.codRestrict Q (fun u => by
    change (u : SFLean.Full.Operators.FormJet H ι) ∈ (Q : Set _)
    rw [hQ]
    apply hDE
    rw [← hP]
    exact u.property)
  refine ⟨P, hP, ?_⟩
  exact hcompact.comp_clm inclusion

end SFLean.Full.W.OPW021
