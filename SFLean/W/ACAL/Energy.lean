module

public import SFLean.Full.Contrib.ACAL.Energy
public import SFLean.Full.Fix2.THM1.AdapterProofs
public import SFLean.W.ACAL.Dict
public import SFLean.W.F2TA004.HeatMoment
public import SFLean.W.THW039.Domain
public import SFLean.W.THW051.TorusOrbital
public import SFLean.W.THX005.GibbsVariation
public import SFLean.W.THW023.StateLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SFLean.Full.W.ACAL
open SFLean.Full.Contrib.ACAL
open SFLean.Full.Thermal.Energy SFLean.Full.Fix2.THM1

theorem rawEnergyData (hbasis : ∀ p, MinmaxBasisStatementV2 p)
    (hheat : SFLean.Full.Contrib.ACAL.HeatComparisonStatement)
    (hstate : SFLean.Full.Contrib.ACAL.GibbsStateStatement)
    (heq : SFLean.Full.Contrib.ACAL.GibbsEqualityStatement)
    (hglobal : SFLean.Full.Contrib.ACAL.GlobalKineticStatement)
    (hnonzero : SFLean.Full.Contrib.ACAL.NonzeroSectorsStatement)
    (htrace : ∀ p, InsertionFrameTraceStatementV2 p) (hperm : ∀ p, PositivePermutationStatementV2 p)
    (Cins Cf C Ccut : ℝ) (hf : 0 < Cf)
    (hcut : InsertionConstantsAtStatementV2 (Ccut/4))
    (hke : SFLean.Full.Thermal.Energy.KineticEntropyStatement (1/2) C)
    (hframe : ∀ p, insertionRegimeV2 p Ccut → FourierFrameAtStatementV2 p Cins Cf)
    (q : SFLean.Full.Contrib.SUPT.Job) (hp : insertionRegimeV2 (energyParameters q) Ccut) :
    ∃ d : ThermalData (energyParameters q).geometry,
      MinmaxBasisStatement (energyParameters q) d ∧ VacuumNormalizationStatementV2 (energyParameters q) d ∧
      SFLean.Full.Thermal.Energy.NonzeroSectorsStatement (energyParameters q) ∧
      SFLean.Full.Thermal.Energy.GibbsStateStatement (energyParameters q) d ∧
      SFLean.Full.Thermal.Energy.GibbsEqualityStatement (energyParameters q) d ∧
      GibbsVariationStatement (energyParameters q) ∧
      RawLowerStatement (energyParameters q) C ∧ RawIncrementStatement (energyParameters q) Cins Cf ∧
      WeightedMinmaxHeatStatementV2 (energyParameters q) := by
  let p := energyParameters q
  obtain ⟨d, hd, h0⟩ := hbasis p hp.1.1
  have hw := SFLean.Full.W.F2TA004.weightedMinmaxHeat_from_heatComparison p d
    hp.1.1 hp.1.2.2.2.1 hd hheat
  obtain ⟨Cheat, _, hcomparison⟩ := hheat
  have hs := heatSummability_v2 p hp.1.1 hp.1.2.2.2.1 ⟨d, hd⟩
    ⟨Cheat, hcomparison p hp.1.1 hp.1.2.2.2.1⟩
  have hn := hnonzero p Ccut hp hcut SFLean.Full.W.THW039.RmsSymmetrizationStatement_holds
  have hk : SFLean.Full.Thermal.Energy.GlobalKineticStatement p := by
    exact hglobal p hp.1 hp.2.1 (SFLean.Full.Contrib.SUPT.length q) rfl
  exact ⟨d, hd, h0, hn, hstate p d hp.1 hd h0 hs hw, heq p d hp.1 hd h0,
    SFLean.Full.W.THX005.gibbsVariation_of_minmax p d hd,
    rawLower_from_kinetic_entropy p C hp.1
      (SFLean.Full.W.THW051.geometry_measure_of_valid p.geometry hp.1.1) hk hke,
    rawIncrement_from_partition p Cins Cf hp.1.2.2.2.1
      (insertionPartition_v2 p Cins Cf hp.1 hf hn hs
        (frameRatio_v2 p Cins Cf hp.1 (hframe p hp) (htrace p) (hperm p))), hw⟩

theorem equilibrium_probability (p : Parameters) (d : ThermalData p.geometry)
    (hd : GibbsCertificationStatementV2 p d) : IsProbabilityMeasure (equilibriumLaw p d) :=
  (SFLean.Full.W.THW023.StateLawStatement_holds p.geometry (radius p) p.N univ
    (gibbs p d p.N (fun _ => 0))
    (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) zeroField_bounded).2.1).1

end SFLean.Full.W.ACAL
