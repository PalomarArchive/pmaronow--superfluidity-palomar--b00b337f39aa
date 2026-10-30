module

public import SFLean.Full.Contrib.AFD.Localization

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def ShellMasksStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ Thermal.Spatial.ShellMasksStatement C

def SpatialObservablesStatement : Prop :=
  KineticEntropyStatement → ∀ q : SUPT.Job, parametersValid (energy q) →
    Fix2.THM1.SpatialObservablesStatementV2 (energy q)

/-- Only the bounded-field outside decrement is used from the energy estimates. -/
def ShellEstimateStatement : Prop :=
  ColorCellRetentionStatement → ColorCloseRetentionStatement →
  ∀ Cinc Cmask Centropy : ℝ, 0 < Cinc → 0 < Cmask → 0 < Centropy →
    Thermal.Spatial.ShellMasksStatement Cmask →
    Thermal.Energy.KineticEntropyStatement (1/3) Centropy →
    ∃ a B E : ℝ, 0 < a ∧ 0 < B ∧ 0 < E ∧
    ∀ (q : SUPT.Job) (b : ℝ), spatialRegime (energy q) b →
      outsideDecrement (energy q) Cinc →
      Thermal.Energy.NonzeroSectorsStatement (energy q) →
      HeatSummabilityStatement (energy q) → Thermal.Energy.GibbsVariationStatement (energy q) →
      TwoColorStatement (energy q) → Thermal.Spatial.ColorCountStatement (energy q) →
      Thermal.Energy.CellEnergyStatement → Thermal.Energy.NearEnergyStatement →
        Fix2.THM1.ShellPenaltyAtStatementV2 (energy q) b a B E Cmask

def ShellAveragingStatement : Prop := Fix2.THM1.AveragedPenaltyStatementV2

def LatticeWeightsStatement : Prop := Fix2.THM1.LatticeWeightsStatementV2

def ScalarSquareStatement : Prop :=
  ∀ a B E : ℝ, 0 < a → ∀ D n : ℝ, 1 ≤ D →
    n - (((a+|B|+1)^2/(4*a))+max E 0)*D ≤ a/D*n*(n-1) - B*n - E

def ExpectedSquareStatement : Prop :=
  LatticeWeightsStatement → ScalarSquareStatement → Fix2.THM1.ExpectedSquareStatementV2

end SFLean.Full.Contrib.AFD
