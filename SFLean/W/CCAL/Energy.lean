module

public import SFLean.W.CCAL.Global
public import SFLean.W.CCAL.Reuse
public import SFLean.W.ACAL.Energy

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SFLean.Full.W.CCAL
open SFLean.Full.Contrib
open SFLean.Full.Thermal.Energy SFLean.Full.Fix2.THM1

/-- The shared assembly accepts the geometry's actual kinetic bound. -/
theorem rawEnergyData_of_global
    (hbasis : ∀ p, MinmaxBasisStatementV2 p)
    (hheat : CCAL.HeatComparisonStatement)
    (hstate : CCAL.GibbsStateStatement) (heq : CCAL.GibbsEqualityStatement)
    (hnonzero : CCAL.NonzeroSectorsStatement)
    (htrace : ∀ p, InsertionFrameTraceStatementV2 p)
    (p : Parameters) (hperm : PositivePermutationStatementV2 p)
    (hglobal : SFLean.Full.Thermal.Energy.GlobalKineticStatement p)
    (Cins Cf C Ccut : ℝ) (hf : 0 < Cf)
    (hcut : InsertionConstantsAtStatementV2 (Ccut/4))
    (hke : SFLean.Full.Thermal.Energy.KineticEntropyStatement (1/2) C)
    (hframe : ∀ p, insertionRegimeV2 p Ccut → FourierFrameAtStatementV2 p Cins Cf)
    (hp : insertionRegimeV2 p Ccut) :
    ∃ d : ThermalData p.geometry,
      MinmaxBasisStatement p d ∧ VacuumNormalizationStatementV2 p d ∧
      SFLean.Full.Thermal.Energy.NonzeroSectorsStatement p ∧
      SFLean.Full.Thermal.Energy.GibbsStateStatement p d ∧
      SFLean.Full.Thermal.Energy.GibbsEqualityStatement p d ∧ GibbsVariationStatement p ∧
      RawLowerStatement p C ∧ RawIncrementStatement p Cins Cf ∧ WeightedMinmaxHeatStatementV2 p := by
  obtain ⟨d, hd, h0⟩ := hbasis p hp.1.1
  have hw := SFLean.Full.W.F2TA004.weightedMinmaxHeat_from_heatComparison p d
    hp.1.1 hp.1.2.2.2.1 hd hheat
  obtain ⟨Cheat, _, hcomparison⟩ := hheat
  have hs := heatSummability_v2 p hp.1.1 hp.1.2.2.2.1 ⟨d, hd⟩
    ⟨Cheat, hcomparison p hp.1.1 hp.1.2.2.2.1⟩
  have hn := hnonzero p Ccut hp hcut SFLean.Full.W.THW039.RmsSymmetrizationStatement_holds
  exact ⟨d, hd, h0, hn, hstate p d hp.1 hd h0 hs hw, heq p d hp.1 hd h0,
    SFLean.Full.W.THX005.gibbsVariation_of_minmax p d hd,
    rawLower_from_kinetic_entropy p C hp.1
      (SFLean.Full.W.THW051.geometry_measure_of_valid p.geometry hp.1.1) hglobal hke,
    rawIncrement_from_partition p Cins Cf hp.1.2.2.2.1
      (insertionPartition_v2 p Cins Cf hp.1 hf hn hs
        (frameRatio_v2 p Cins Cf hp.1 (hframe p hp) (htrace p) hperm)), hw⟩

end SFLean.Full.W.CCAL
