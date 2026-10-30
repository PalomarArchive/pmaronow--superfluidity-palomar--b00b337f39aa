module

public import SFLean.Full.Contrib.AFD.Localization

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD34
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- The bounded-observable identity for the first-coordinate color marginal. -/
def InsideObservableStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (AFD.energy q) →
    ∀ J O m (σ : State (AFD.energy q).geometry J) l,
    masksValid (AFD.energy q).geometry O m →
    stateValid (radius (AFD.energy q)) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid (AFD.energy q) O l →
    ∀ j : Fin (J+1), 0 < l.weight j → ∀ f : Config j.val → ℝ,
    Measurable f → (∃ C : ℝ, ∀ X, |f X| ≤ C) →
      l.weight j * expect (l.inside j) f =
        (Nat.choose J j.val : ℝ) * expect σ (fun X =>
          sectorFactor m j.val X ^ 2 *
            f (fun i => X (Fin.castLE (Nat.le_of_lt_succ j.isLt) i)))

end SFLean.Full.Contrib.AFD34
