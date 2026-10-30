module

public import SFLean.Full.Contrib.CFD.Thermal

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def ColorIsometryStatement : Prop := AFD.ColorIsometryStatement
def DensitySpectralizationStatement : Prop := AFD.DensitySpectralizationStatement
def ColorCountStatement : Prop := AFD.ColorCountStatement
def CellEnergyStatement : Prop := AFD.CellEnergyStatement
def NearEnergyStatement : Prop := AFD.NearEnergyStatement

/-- The same marginal construction on each native compact smooth closure. -/
def ColorSpectralStatement : Prop :=
  ColorIsometryStatement → DensitySpectralizationStatement →
    ∀ p : Parameters, parametersValid p → ColorSpectralizationStatement p

def ColorDomainStatement : Prop :=
  KineticEntropyStatement → ∀ p : Parameters, parametersValid p →
    Fix2.THM1.ColorMarginalDomainStatementV2 p

def ColorKineticStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J O m (σ : State p.geometry J) l,
    masksValid p.geometry O m → stateValid (radius p) univ σ →
    finiteKinetic σ → localizationRelation σ m l → localizationValid p O l →
    stateKinetic σ + expect σ (particleSum (maskCost m)) =
      ∑ j, l.weight j * (stateKinetic (l.inside j) + stateKinetic (l.outside j))

def ColorFieldStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J O m (σ : State p.geometry J) l,
    masksValid p.geometry O m → stateValid (radius p) univ σ →
    finiteKinetic σ → localizationRelation σ m l → localizationValid p O l →
    ∀ W, boundedField W → expect σ (particleSum W) =
      ∑ j, l.weight j * (expect (l.inside j) (particleSum W) +
        expect (l.outside j) (particleSum W))

def ColorEntropyStatement : Prop :=
  SUPT.EntropySSAStatement → ColorIsometryStatement →
    ∀ p : Parameters, parametersValid p →
      Thermal.Spatial.ColorDomainStatement p → Thermal.Spatial.ColorEntropyStatement p

def ColorCellRetentionStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ J (A : Finset Site) h Cmask O m (σ : State p.geometry J) l,
    A.Nonempty → sitesValid p.geometry A → 0 ≤ h →
    Fix2.THM1.ShellMaskBoundsStatementV2 p.geometry A h Cmask O m →
    stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid p O l →
      expect σ (fun X => ∑' v : Site,
        (if distanceTo p.geometry A (sitePoint v)+1 ≤ h then 1 else 0 : ℝ)*
        (cellCount p.geometry Finset.univ v X : ℝ)*
          ((cellCount p.geometry Finset.univ v X : ℝ)-1)) ≤
        ∑ j, l.weight j * expect (l.inside j) (pairCount p.geometry Finset.univ)

def ColorCloseRetentionStatement : Prop :=
  ∀ (p : Parameters) b, spatialRegime p b →
    ∀ J (A : Finset Site) h Cmask O m (σ : State p.geometry J) l,
    A.Nonempty → sitesValid p.geometry A → 8 ≤ h →
    Fix2.THM1.ShellMaskBoundsStatementV2 p.geometry A h Cmask O m →
    stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid p O l →
      expect σ (localizedClose p.geometry A (scale p b)) ≤
        ∑ j, l.weight j * expect (l.inside j)
          (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ))

end SFLean.Full.Contrib.CFD
