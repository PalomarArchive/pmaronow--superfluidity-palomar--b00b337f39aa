module

public import SFLean.Statements.Skeleton.Hypotheses

@[expose] public section

namespace SFLean.Skeleton

/-- Remark A.2(1) (`rem:walls-constants`): numerical cutoffs for the container spatial choices. -/
def ContainerSpatialChoiceStatement (W : World) : Prop :=
  ∃ αstar ellStar Cstar : ℝ, 2 ≤ αstar ∧ 0 < ellStar ∧ 0 < Cstar ∧
    ∃ bStar : ℝ → ℝ, (∀ θ0 > 0, bStar θ0 ∈ Set.Ioo 0 1) ∧
      ∀ α0 ≥ αstar, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ellStar →
        ∀ θ0 : ℝ, 0 < θ0 → 3 * θ0 < ℓ / 2 →
          ∀ b0 : ℝ, 0 < b0 → b0 ≤ bStar θ0 → ∀ Creg ≥ Cstar,
            W.containerSpatial ⟨α0, ℓ, θ0, b0, Creg⟩

/-- Remark A.2(2) (`rem:walls-constants`): selected rotation invariance of the threshold.
The stronger depth-independence assertion is omitted; L1 uses the single depth 64. -/
def WallsRotationThresholdStatement (W : World) : Prop :=
  ∀ Ω : Container, Ω.Valid → ∀ Θ : Rotation, IsRotation Θ →
    ∀ R0 : ℝ, 12 < R0 → W.KOmega (W.rotate Θ Ω) R0 = W.KOmega Ω R0

/-- Proposition A.9(1) (`prop:walls-increments`): selected nonempty-configuration conclusion only.
The density threshold depends on alpha0 alone and is uniform in the remaining spatial data.
The form-domain, partition-function and free-energy conclusions are outside this projection. -/
def PropWallsNonemptyStatement (W : World) : Prop :=
  ∀ α0 : ℝ, (∃ sc : Spatial, SpatialAdmissible W sc ∧ sc.α0 = α0) →
    ∃ D1 : ℝ, ∀ sc : Spatial, SpatialAdmissible W sc → sc.α0 = α0 →
    ∀ Ω : Container, Ω.Valid → ∀ q : ScaledParams,
      W.KOmega Ω 64 ≤ q.K → D1 ≤ q.D (.box Ω) →
      ThermalWindow sc (.box Ω) q kappaT →
      ∀ j : ℕ, j ≤ 2 * q.N → W.cfg (.box Ω) j q.K (q.r (.box Ω))

end SFLean.Skeleton
