module

public import SFLean.Statements.Skeleton.Hypotheses

@[expose] public section

namespace SFLean.Skeleton

/-- Section 8.1 and Appendix B (`sec:thermal-setting`, `prop:temp-spatial`):
the monotone spatial choices quoted from BEC Sections 4–5.
The cutoff for each choice is bound before the next spatial variable.
-/
def TorusSpatialChoiceStatement (W : World) : Prop :=
  ∃ αstar : ℝ, ∀ α0 ≥ αstar, 2 ≤ α0 →
    ∃ ellStar > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ellStar →
      ∀ θ0 : ℝ, 0 < θ0 → 3 * θ0 < ℓ / 2 →
        ∃ bStar ∈ Set.Ioo (0 : ℝ) 1, ∀ b0 : ℝ, 0 < b0 → b0 ≤ bStar →
          ∃ Cstar > 0, ∀ Creg ≥ Cstar,
            W.torusSpatial ⟨α0, ℓ, θ0, b0, Creg⟩

end SFLean.Skeleton
