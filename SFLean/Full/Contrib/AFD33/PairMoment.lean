module

public import SFLean.Full.Contrib.AFD.Localization

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD33
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def orderedPairs {J : ℕ} (F : Point × Point → ℝ) (X : Config J) : ℝ :=
  ∑ i, ∑ k, if i ≠ k then F (X i, X k) else 0

def insidePairKernel (m : Masks) (F : Point × Point → ℝ) (z : Point × Point) : ℝ :=
  m.inside z.1 ^ 2 * m.inside z.2 ^ 2 * F z

/-- The second factorial moment of the actual inside-color position laws. -/
def ColorOrderedPairMomentStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J O m (σ : State p.geometry J) l,
    masksValid p.geometry O m → stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid p O l →
    ∀ F : Point × Point → ℝ, Measurable F → (∀ z, 0 ≤ F z ∧ F z ≤ 1) →
      (∑ j, l.weight j * expect (l.inside j) (orderedPairs F)) =
        expect σ (orderedPairs (insidePairKernel m F))

end SFLean.Full.Contrib.AFD33
