module

public import SFLean.Full.Contrib.ACAL.Close

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.Contrib.ACAL50
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

def shellPairs {j : ℕ} (g : Geometry) (A : Finset Site) (h : ℝ)
    (X : Config j) : ℝ :=
  ∑' v : Site, (if distanceTo g A (sitePoint v)+1 ≤ h then 1 else 0 : ℝ) *
    (cellCount g Finset.univ v X : ℝ) * ((cellCount g Finset.univ v X : ℝ)-1)

/-- The first color retains all ordered pairs in cells covered by its unit mask. -/
def ColorCellRetentionStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J (A : Finset Site) h Cmask O m (σ : State p.geometry J) l,
    A.Nonempty → sitesValid p.geometry A → 0 ≤ h →
    ShellMaskBoundsStatementV2 p.geometry A h Cmask O m →
    stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid p O l →
      expect σ (shellPairs p.geometry A h) ≤
        ∑ j, l.weight j * expect (l.inside j) (pairCount p.geometry Finset.univ)

/-- The two labels of every tested close pair lie in the first color for these shells. -/
def ColorCloseRetentionStatement : Prop :=
  ∀ (p : Parameters) b, spatialRegime p b →
    ∀ J (A : Finset Site) h Cmask O m (σ : State p.geometry J) l,
    A.Nonempty → sitesValid p.geometry A → 8 ≤ h →
    ShellMaskBoundsStatementV2 p.geometry A h Cmask O m →
    stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid p O l →
      expect σ (localizedClose p.geometry A (scale p b)) ≤
        ∑ j, l.weight j * expect (l.inside j)
          (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ))

end SFLean.Full.Contrib.ACAL50
