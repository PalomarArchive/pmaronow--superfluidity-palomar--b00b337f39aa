module

public import SFLean.Full.Response.BlockOperatorNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace SFLean.Full.W.WRX005
open SFLean.Full.Response

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem SelfAdjointGraphMaximalityStatement_holds : SelfAdjointGraphMaximalityStatement H := by
  intro A C hA hC hsub
  have hAC : A ≤ C := LinearPMap.le_of_le_graph hsub
  have hCC : C.IsFormalAdjoint C := by
    simpa only [LinearPMap.isSelfAdjoint_def.mp hC] using
      C.adjoint_isFormalAdjoint hC.dense_domain
  have hCA : A.IsFormalAdjoint C := by
    intro x y
    have hx := @hAC.2 x ⟨x, hAC.1 x.property⟩ rfl
    rw [hx]
    exact hCC _ y
  have hle : C ≤ A.adjoint := hCA.le_adjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hle
  exact Set.Subset.antisymm hsub (LinearPMap.le_graph_of_le hle)

end SFLean.Full.W.WRX005
