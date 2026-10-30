module

public import SFLean.Full.Contrib.AFD.Thermal

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def ColorIsometryStatement : Prop := ColorSectorIsometryStatement

def DensitySpectralizationStatement : Prop := Thermal.Energy.DensitySpectralizationStatement

def ColorSpectralStatement : Prop :=
  ColorIsometryStatement → DensitySpectralizationStatement →
    ∀ q : SUPT.Job, parametersValid (energy q) → ColorSpectralizationStatement (energy q)

def ColorDomainStatement : Prop :=
  KineticEntropyStatement → ∀ q : SUPT.Job, parametersValid (energy q) →
    Fix2.THM1.ColorMarginalDomainStatementV2 (energy q)

def ColorKineticStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (energy q) →
    ∀ J O m (σ : State (energy q).geometry J) l,
    masksValid (energy q).geometry O m → stateValid (radius (energy q)) univ σ →
    finiteKinetic σ → localizationRelation σ m l → localizationValid (energy q) O l →
    stateKinetic σ + expect σ (particleSum (maskCost m)) =
      ∑ j, l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j))

def ColorFieldStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (energy q) →
    ∀ J O m (σ : State (energy q).geometry J) l,
    masksValid (energy q).geometry O m → stateValid (radius (energy q)) univ σ →
    finiteKinetic σ → localizationRelation σ m l → localizationValid (energy q) O l →
    ∀ W, boundedField W → expect σ (particleSum W) =
      ∑ j, l.weight j * (expect (l.inside j) (particleSum W) +
        expect (l.outside j) (particleSum W))

def ColorEntropyStatement : Prop :=
  SUPT.EntropySSAStatement → ColorIsometryStatement →
    ∀ q : SUPT.Job, parametersValid (energy q) →
      Thermal.Spatial.ColorDomainStatement (energy q) →
        Thermal.Spatial.ColorEntropyStatement (energy q)

def ColorCountStatement : Prop := ∀ p, Thermal.Spatial.ColorCountStatement p

def CellEnergyStatement : Prop := Thermal.Energy.CellEnergyStatement

def NearEnergyStatement : Prop := Thermal.Energy.NearEnergyStatement

/-- Cells wholly in the first-color region retain every ordered pair. -/
def ColorCellRetentionStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (energy q) →
    ∀ J (A : Finset Site) h Cmask O m (σ : State (energy q).geometry J) l,
    A.Nonempty → sitesValid (energy q).geometry A → 0 ≤ h →
    Fix2.THM1.ShellMaskBoundsStatementV2 (energy q).geometry A h Cmask O m →
    stateValid (radius (energy q)) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid (energy q) O l →
      expect σ (fun X => ∑' v : Site,
        (if distanceTo (energy q).geometry A (sitePoint v)+1 ≤ h then 1 else 0 : ℝ)*
        (cellCount (energy q).geometry Finset.univ v X : ℝ)*
          ((cellCount (energy q).geometry Finset.univ v X : ℝ)-1)) ≤
        ∑ j, l.weight j * expect (l.inside j) (pairCount (energy q).geometry Finset.univ)

/-- At h at least eight, both labels of each localized close pair are retained. -/
def ColorCloseRetentionStatement : Prop :=
  ∀ (q : SUPT.Job) b, spatialRegime (energy q) b →
    ∀ J (A : Finset Site) h Cmask O m (σ : State (energy q).geometry J) l,
    A.Nonempty → sitesValid (energy q).geometry A → 8 ≤ h →
    Fix2.THM1.ShellMaskBoundsStatementV2 (energy q).geometry A h Cmask O m →
    stateValid (radius (energy q)) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid (energy q) O l →
      expect σ (localizedClose (energy q).geometry A (scale (energy q) b)) ≤
        ∑ j, l.weight j * expect (l.inside j)
          (fun X => (nearCount (energy q).geometry Finset.univ (scale (energy q) b) X : ℝ))

end SFLean.Full.Contrib.AFD
