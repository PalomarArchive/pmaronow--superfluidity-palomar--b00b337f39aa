module

public import SFLean.Full.Contrib.ACAL.Profiles

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.ACAL35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Unit cells bound both the number of sites and the central-region volume. -/
def CellVolumeStatement : Prop :=
  ∀ g, geometryValid g → ∀ A : Finset Site, A.Nonempty → interiorSites g A →
    (A.card : ℝ) ≤ size g ∧ regionSize g (centralRegion g A (1/2)) ≤ (A.card : ℝ)

/-- A fixed removal mask has a common cost for every prescribed central profile. -/
def RemovalCostStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters), parametersValid p →
    ∀ A phi Cphi, interiorSites p.geometry A →
      SFLean.Full.Fix2.THM1.ShortageProfileStatementV2 p A phi Cphi →
      ∀ x, (SFLean.Full.Fix2.THM1.removalMasksV2 p.geometry A).inside x ^ 2 +
        maskCost (SFLean.Full.Fix2.THM1.removalMasksV2 p.geometry A) x ≤ C * phi x

/-- The outside marginal vanishes where the inside mask is one. -/
def OutsideSupportStatement : Prop :=
  ∀ (p : Parameters), parametersValid p → ∀ J O m (σ : State p.geometry J)
    (l : LocalizationData p.geometry J) (A : Finset Site),
    masksValid p.geometry O m → stateValid (radius p) univ σ →
    localizationRelation σ m l → localizationValid p O l →
    (∀ x ∈ centralRegion p.geometry A (1/4), m.inside x = 1) →
    ∀ j, 0 < l.weight j →
      ∀ᵐ X ∂positionLaw (l.outside j), ∀ i, X i ∉ centralRegion p.geometry A (1/4)

end SFLean.Full.Contrib.ACAL35
