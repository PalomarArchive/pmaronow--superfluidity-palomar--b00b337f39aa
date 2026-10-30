module

public import SFLean.Full.Contrib.ARM18.KineticFiber

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace SFLean.Full.Contrib.ARM1801

open SFLean.Full.Thermal.Energy

def insertionMultiplier {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (Y : Config (j+1)) : ℂ :=
  normalizedOrbital g r w (Fin.tail Y) (Y 0)

/-- Identification of the weak gradients of an existing inserted form vector. -/
def InsertionGradientRuleStatement : Prop :=
  ∀ L : OAI.HardSphere.Length, geometryValid (.torus L) →
  ∀ r w j (u : Jet (.torus L) j) (v : Jet (.torus L) (j+1)),
    0 < r → orbitalValid (.torus L) w →
    u ∈ formDomain (.torus L) r j univ false →
    v ∈ formDomain (.torus L) r (j+1) univ false →
    insertionRelation r w u v →
    ∀ᵐ Y ∂configLaw (.torus L) (j+1),
      (∀ c : Fin 3, v.2 (0,c) Y =
        u.1 (Fin.tail Y) * derivative (j+1) (insertionMultiplier (.torus L) r w) (0,c) Y) ∧
      (∀ q : Direction j, v.2 (q.1.succ,q.2) Y =
        insertionMultiplier (.torus L) r w Y * u.2 q (Fin.tail Y) +
          u.1 (Fin.tail Y) *
            derivative (j+1) (insertionMultiplier (.torus L) r w) (q.1.succ,q.2) Y)

/-- Global regularity of the concrete multiplier with its clipped denominator. -/
def NormalizedMultiplierLipschitzStatement : Prop :=
  ∀ L : OAI.HardSphere.Length, ∀ r w j,
    0 < r → orbitalValid (.torus L) w →
    ∃ K : ℝ≥0, LipschitzWith K (insertionMultiplier (j := j) (.torus L) r w)

end SFLean.Full.Contrib.ARM1801
