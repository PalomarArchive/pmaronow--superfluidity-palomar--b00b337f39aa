module

public import SFLean.Full.Contrib.RESID301.Energy

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set

namespace SFLean.Full.W.RESID401S

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def inclusionIsometry (D E : Submodule ℂ H) (h : D ≤ E) : D →ₗᵢ[ℂ] E where
  toFun f := ⟨f.val, h f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem inclusionIsometry_coe (D E : Submodule ℂ H) (h : D ≤ E) (f : D) :
    (inclusionIsometry D E h f : H) = (f : H) := rfl

theorem inclusionIsometry_mem_range (D E : Submodule ℂ H) (h : D ≤ E) (f : E) :
    f ∈ range (inclusionIsometry D E h) ↔ (f : H) ∈ D := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.property
  · intro hf
    exact ⟨⟨f.val, hf⟩, Subtype.ext rfl⟩

end SFLean.Full.W.RESID401S
