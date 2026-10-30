module

public import SFLean.Full.Contrib.DEDUP06.Differential

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.Contrib.RESID2
open SFLean.Full.Thermal.Energy

def ContainerInsertionProductRuleStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) → ∀ r w j (u : Jet (.container U) j) (v : Jet (.container U) (j+1)),
    0 < r → orbitalValid (.container U) w →
    u ∈ formDomain (.container U) r j univ false → v ∈ formDomain (.container U) r (j+1) univ false →
    insertionRelation r w u v →
    ∀ᵐ Y ∂configLaw (.container U) (j+1),
      (∀ c : Fin 3, v.2 (0,c) Y = u.1 (Fin.tail Y) *
        derivative (j+1) (SFLean.Full.Contrib.DEDUP06.multiplier (.container U) r w) (0,c) Y) ∧
      ∀ q : Direction j, v.2 (q.1.succ,q.2) Y =
        SFLean.Full.Contrib.DEDUP06.multiplier (.container U) r w Y * u.2 q (Fin.tail Y) +
          u.1 (Fin.tail Y) * derivative (j+1) (SFLean.Full.Contrib.DEDUP06.multiplier (.container U) r w) (q.1.succ,q.2) Y

/-- Normalization cancels old-coordinate orbital cross terms on the positive-mass region. -/
def ContainerNormalizationOrthogonalityStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) → ∀ r w, 0 < r → orbitalValid (.container U) w → ∀ j,
    ∀ᵐ X ∂configLaw (.container U) j, 3/4 ≤ fiberMass (.container U) r w X → ∀ q : Direction j,
      Integrable (fun y => (normalizedOrbital (.container U) r w X y : ℂ) *
        derivative (j+1) (SFLean.Full.Contrib.DEDUP06.multiplier (.container U) r w) (q.1.succ,q.2) (Fin.cons y X)) (pointLaw (.container U)) ∧
      (∫ y, (normalizedOrbital (.container U) r w X y : ℂ) *
        derivative (j+1) (SFLean.Full.Contrib.DEDUP06.multiplier (.container U) r w) (q.1.succ,q.2) (Fin.cons y X) ∂pointLaw (.container U)) = 0

end SFLean.Full.Contrib.RESID2
