module

public import SFLean.Full.Contrib.DEDUP.Insertion

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.Contrib.DEDUP06

open SFLean.Full.Thermal.Energy

def multiplier {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (Y : Config (j+1)) : ℂ :=
  (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)

/-- Identification of the gradients of two labelled form jets related by insertion. -/
def InsertionProductRuleStatement : Prop :=
  ∀ g, geometryValid g → ∀ r w j (u : Jet g j) (v : Jet g (j+1)),
    0 < r → orbitalValid g w →
    u ∈ formDomain g r j univ false → v ∈ formDomain g r (j+1) univ false →
    insertionRelation r w u v →
    ∀ᵐ Y ∂configLaw g (j+1),
      (∀ c : Fin 3, v.2 (0,c) Y = u.1 (Fin.tail Y) *
        derivative (j+1) (multiplier g r w) (0,c) Y) ∧
      ∀ q : Direction j, v.2 (q.1.succ,q.2) Y =
        multiplier g r w Y * u.2 q (Fin.tail Y) +
          u.1 (Fin.tail Y) * derivative (j+1) (multiplier g r w) (q.1.succ,q.2) Y

/-- Normalization cancels old-coordinate orbital cross terms on the positive-mass region. -/
def NormalizationOrthogonalityStatement : Prop :=
  ∀ g, geometryValid g → ∀ r w, 0 < r → orbitalValid g w → ∀ j,
    ∀ᵐ X ∂configLaw g j, 3/4 ≤ fiberMass g r w X → ∀ q : Direction j,
      Integrable (fun y => (normalizedOrbital g r w X y : ℂ) *
        derivative (j+1) (multiplier g r w) (q.1.succ,q.2) (Fin.cons y X)) (pointLaw g) ∧
      (∫ y, (normalizedOrbital g r w X y : ℂ) *
        derivative (j+1) (multiplier g r w) (q.1.succ,q.2) (Fin.cons y X) ∂pointLaw g) = 0

end SFLean.Full.Contrib.DEDUP06
