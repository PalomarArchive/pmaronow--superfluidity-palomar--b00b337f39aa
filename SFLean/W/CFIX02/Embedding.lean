module

public import SFLean.W.CFIX02.FormHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set

namespace SFLean.Full.W.CFIX02

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι]

theorem formEmbedding_mk (D : Submodule ℂ (Operators.FormJet H ι))
    (u : Operators.FormJet H ι) (hu : u ∈ D)
    (hs : Operators.scalar u ∈ Operators.physicalSpace (D : Set (Operators.FormJet H ι))) :
    formEmbedding D ⟨u, hu⟩ = (⟨Operators.scalar u, hs⟩ : Operators.physicalSpace
      (D : Set (Operators.FormJet H ι))) := rfl

end SFLean.Full.W.CFIX02
