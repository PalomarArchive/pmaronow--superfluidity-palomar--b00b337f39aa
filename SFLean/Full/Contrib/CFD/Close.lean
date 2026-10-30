module

public import SFLean.W.CFD.Glue
public import SFLean.W.CFD.Orbital
public import SFLean.W.CFD.Torus
public import SFLean.Full.Fix2.THM1.AdapterProofs
public import SFLean.W.F2TA004.HeatMoment
public import SFLean.W.THW039.Domain
public import SFLean.W.THW049.Temperature

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy

theorem fieldDensity_of_leaves
    (hcore : ContainerCoreStatement) (hweak : WeakBasisStatement)
    (hrows : FieldRowsStatement) (hconv : FieldConvolutionStatement)
    (hlaw : FieldGibbsLawStatement) (hheat : HeatComparisonStatement)
    (hke : KineticEntropyStatement) (hgibbs : GibbsStateStatement)
    (hequality : GibbsEqualityStatement) (hvariation : GibbsVariationStatement)
    (hinsert : NormalizedInsertionStatement) (hframeEnergy : FrameEnergyStatement)
    (hframes : FourierFrameStatement) (htrace : FrameTraceStatement)
    (hperm : PositivePermutationStatement) (hspectral : ColorSpectralStatement)
    (hdomain : ColorDomainStatement) (hkinetic : ColorKineticStatement)
    (hfield : ColorFieldStatement) (hentropy : ColorEntropyStatement)
    (hmasks : ShellMasksStatement) (hretainCell : ColorCellRetentionStatement)
    (hretainClose : ColorCloseRetentionStatement) (hobs : SpatialObservablesStatement)
    (hshell : ShellEstimateStatement) (haverage : ShellAveragingStatement)
    (hlattice : LatticeWeightsStatement) (hsquare : ExpectedSquareStatement) :
    SFLean.Full.Contrib.SUPC.FieldDensityStatement := by
  intro hFK hRemoval s hs
  obtain ⟨Ccut, Cins, Cf, hcut, hins, hf, hconstants, _, hframe⟩ :=
    hframes hinsert hframeEnergy
  obtain ⟨Centropy, hCentropy, hke'⟩ := hke
  have hkeAll : KineticEntropyStatement := ⟨Centropy, hCentropy, hke'⟩
  obtain ⟨Cmask, hmask, hmask'⟩ := hmasks
  obtain ⟨a, B, E, ha, hB, hE, hsh⟩ :=
    hshell hretainCell hretainClose (Cins+5/4) Cmask Centropy
      (by linarith) hmask hCentropy hmask' hke'
  obtain ⟨a', B', E', ha', _, _, _, hav⟩ := haverage a B E Cmask ha hB hE hmask
  obtain ⟨C, hC, hsq⟩ := hsquare hlattice W.CFD.ScalarSquareStatement_holds a' B' E' ha'
  have ha0 : 2 ≤ s.alpha0 := hs.1.1
  have hb : 0 < s.b := hs.1.2.2.2.2.2.1
  have hb1 : s.b < 1 := hs.1.2.2.2.2.2.2.1
  obtain ⟨Dnum, _, hnum⟩ :=
    W.THW049.TemperatureThresholdStatement_holds s.alpha0 Centropy Cf Ccut s.b
      ha0 hCentropy hf hcut hb hb1
  obtain ⟨_, Dpos, _, _, hpositive⟩ := hRemoval hFK s hs
  let D0 := max 3 (max Dpos Dnum)
  refine ⟨Real.exp 1*C, D0, mul_pos (Real.exp_pos _) hC,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro q hq
  have hq3 : SUPC.InRange s 3 q := SUPC.inRange_mono s (le_max_left _ _) q hq
  have hqp : SUPC.InRange s Dpos q :=
    SUPC.inRange_mono s ((le_max_left _ _).trans (le_max_right _ _)) q hq
  obtain ⟨hp, haw, htw⟩ := W.CFD.ParameterDictionaryStatement_holds s hs q hq3
  have hD : Dnum ≤ density (energy q) := by
    rw [W.CFD.energy_density]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hq.2.2.2.2.2.1
  have htmp := hnum (energy q) .logarithmic hp haw hD htw
  have hreg : Fix2.THM1.insertionRegimeV2 (energy q) Ccut :=
    ⟨hp, htmp.2.1.2.1, hcut, htmp.2.2.2.2, W.CFD.VolumeOrbitalStatement_holds q hq.1⟩
  have hn : Thermal.Energy.NonzeroSectorsStatement (energy q) :=
    W.CFD.NonzeroSectorsStatement_holds (energy q) Ccut hreg hconstants
      W.THW039.RmsSymmetrizationStatement_holds
  obtain ⟨e, he⟩ := hweak (energy q) hp hp.1
  obtain ⟨d, hd, h0⟩ := W.CFD.basis_of_weak (energy q) e he
    (W.CFD.MinmaxIdentificationStatement_holds (energy q) e)
  obtain ⟨Cheat, hCheat, hcomparison⟩ := hheat
  have hheatAll : HeatComparisonStatement := ⟨Cheat, hCheat, hcomparison⟩
  have hheat' : HeatSummabilityStatement (energy q) :=
    Fix2.THM1.heatSummability_v2 (energy q) hp.1 hp.2.2.2.1
      ⟨d, hd⟩ ⟨Cheat, hcomparison (energy q) hp.1 hp.2.2.2.1⟩
  have hmoment := W.F2TA004.weightedMinmaxHeat_from_heatComparison
    (energy q) d hp.1 hp.2.2.2.1 hd hheatAll
  have hg : Thermal.Energy.GibbsStateStatement (energy q) d :=
    hgibbs hkeAll (energy q) d hp hd h0 hheat' hmoment
  have heq : Thermal.Energy.GibbsEqualityStatement (energy q) d :=
    hequality (energy q) d hp hd h0
  have hratio := Fix2.THM1.frameRatio_v2 (energy q) Cins Cf hp
    (hframe (energy q) hreg) (htrace (energy q)) (hperm hFK hcore q)
  have hinc := Fix2.THM1.rawIncrement_from_partition_v2 (energy q) Cins Cf
    hp hf hn hheat' hratio (Fix2.THM1.insertionPartition_v2 (energy q) Cins Cf)
  have hupper := upper_from_raw (energy q) Cins Cf htmp.2.1.2.1 hinc htmp.2.2.2.1
  have hout := W.CFD.OutsideDecrementStatement_holds (energy q) (Cins+5/4) hupper
  have hdom : Thermal.Spatial.ColorDomainStatement (energy q) :=
    Fix2.THM1.colorDomain_assembly_v2 (energy q) hp.1
      (hspectral W.CFD.ColorIsometryStatement_holds W.CFD.DensitySpectralizationStatement_holds
        (energy q) hp) (hdomain hkeAll (energy q) hp)
  have hcolor := Thermal.Spatial.twoColor_assembly (energy q) hp.2.2.2.1.le hdom
    (W.CFD.colorEnergy_of_balances hkinetic hfield (energy q) hp)
    (hentropy SUPC.entropySSA W.CFD.ColorIsometryStatement_holds (energy q) hp hdom)
  have hshell' := hsh (energy q) s.b htmp.2.1 hout hn hheat' (hvariation (energy q) hp)
    hcolor (W.CFD.ColorCountStatement_holds (energy q)) W.CFD.CellEnergyStatement_holds
      W.CFD.NearEnergyStatement_holds
  have hav' := hav (energy q) s.b htmp.2.1 hshell'
  have hobs' := hobs hkeAll (energy q) hp hp.1
  have hpen := Thermal.Spatial.penalty_assembly (energy q) d s.b a' B' E' C hobs' hav'
    (hsq (energy q) hp htmp.2.1.2.2.1)
  have hden := Thermal.Spatial.density_from_penalty (energy q) d s.b a' C
    hp.2.2.1 ha'.le hb hg heq hn hobs' hpen
  refine ⟨(hpositive q hqp).1, ?_⟩
  apply W.CFD.transfer_density q d (Real.exp 1*C) ?_ hden
  intro J hJ W hW
  have hW' : Thermal.Slab.boundedField (physical (energy q)).geometry W := by
    simpa only [SFLean.Full.W.CFD.physical_geometry] using hW
  have hh := hlaw (energy q) hp d hd h0 hheat' hg (hrows hFK hcore q hp d hd hheat')
    (hconv hFK q hp) (SFLean.Full.W.CFD.ConfigurationLawStatement_holds (energy q))
    J hJ (hn J (by change J ≤ 2*q.N; omega)) W hW'
  have he : Thermal.Slab.fieldEquilibrium (physical (energy q)) J W =
      Thermal.Slab.fieldEquilibrium (SUPC.native q) J W := by
    rw [SFLean.Full.W.CFD.physical_native]
    rfl
  exact hh.trans he

end SFLean.Full.Contrib.CFD
