module

public import SFLean.Full.Contrib.CFD.Localization

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def ShellMasksStatement : Prop := AFD.ShellMasksStatement
def ShellAveragingStatement : Prop := AFD.ShellAveragingStatement
def LatticeWeightsStatement : Prop := AFD.LatticeWeightsStatement
def ScalarSquareStatement : Prop := AFD.ScalarSquareStatement
def ExpectedSquareStatement : Prop := AFD.ExpectedSquareStatement

def SpatialObservablesStatement : Prop :=
  KineticEntropyStatement → ∀ p : Parameters, parametersValid p →
    Fix2.THM1.SpatialObservablesStatementV2 p

/-- Only adjacent bounded-field increments enter the outside estimate. -/
def ShellEstimateStatement : Prop :=
  ColorCellRetentionStatement → ColorCloseRetentionStatement →
  ∀ Cinc Cmask Centropy : ℝ, 0 < Cinc → 0 < Cmask → 0 < Centropy →
    Thermal.Spatial.ShellMasksStatement Cmask →
    Thermal.Energy.KineticEntropyStatement (1/3) Centropy →
    ∃ a B E : ℝ, 0 < a ∧ 0 < B ∧ 0 < E ∧
    ∀ (p : Parameters) (b : ℝ), spatialRegime p b →
      AFD.outsideDecrement p Cinc → Thermal.Energy.NonzeroSectorsStatement p →
      HeatSummabilityStatement p → Thermal.Energy.GibbsVariationStatement p →
      TwoColorStatement p → Thermal.Spatial.ColorCountStatement p →
      Thermal.Energy.CellEnergyStatement → Thermal.Energy.NearEnergyStatement →
        Fix2.THM1.ShellPenaltyAtStatementV2 p b a B E Cmask

end SFLean.Full.Contrib.CFD
