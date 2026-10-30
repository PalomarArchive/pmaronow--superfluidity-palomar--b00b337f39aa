module

public import SFLean.Full.Contrib.AFD3301.InsideLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD3301
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.AFD33

/-- The position test identity only for positive-mass inside marginals. -/
def ColorPositiveInsidePositionLawStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J O m (σ : State p.geometry J) l,
    masksValid p.geometry O m → stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid p O l →
    ∀ (j : Fin (J+1)), 0 < l.weight j →
    ∀ (f : Config j.val → ℝ) C, 0 ≤ C →
    Measurable f → (∀ X, 0 ≤ f X ∧ f X ≤ C) →
      l.weight j * expect (l.inside j) f =
        (Nat.choose J j.val : ℝ) * expect σ
          (fun X => sectorFactor m j.val X ^ 2 * f (initialConfig j X))

end SFLean.Full.Contrib.AFD3301
