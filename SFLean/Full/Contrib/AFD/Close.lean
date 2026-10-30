module

public import SFLean.W.AFD.Glue
public import SFLean.W.AFD.Nonzero
public import SFLean.W.AFD.Law
public import SFLean.Full.Fix2.THM1.AdapterProofs
public import SFLean.W.F2TA004.HeatMoment
public import SFLean.W.THW039.Domain
public import SFLean.W.THW049.Temperature
public import SFLean.W.THW051.TorusOrbital

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

theorem fieldDensity_of_leaves
    (hcell : CellDictionaryStatement)
    (hweak : WeakBasisStatement) (hminmax : MinmaxIdentificationStatement)
    (hrows : FieldRowsStatement) (hconv : FieldConvolutionStatement)
    (hlaw : FieldGibbsLawStatement) (hheat : HeatComparisonStatement)
    (hke : KineticEntropyStatement) (hgibbs : GibbsStateStatement)
    (hequality : GibbsEqualityStatement) (hvariation : GibbsVariationStatement)
    (hinsert : NormalizedInsertionStatement) (hframeEnergy : FrameEnergyStatement)
    (hframes : FourierFrameStatement)
    (htrace : FrameTraceStatement) (hperm : PositivePermutationStatement)
    (hspectral : ColorSpectralStatement) (hdomain : ColorDomainStatement)
    (hkinetic : ColorKineticStatement) (hfield : ColorFieldStatement)
    (hentropy : ColorEntropyStatement) (hmasks : ShellMasksStatement)
    (hretainCell : ColorCellRetentionStatement) (hretainClose : ColorCloseRetentionStatement)
    (hobs : SpatialObservablesStatement) (hshell : ShellEstimateStatement)
    (haverage : ShellAveragingStatement) (hlattice : LatticeWeightsStatement)
    (hsquare : ExpectedSquareStatement) : SUPT.FieldDensityStatement := by
  intro hFK hTR hSSA hRemoval s hs
  obtain ⟨Ccut, Cins, Cf, hcut, hins, hf, hconstants, _, hframe⟩ :=
    hframes hinsert hframeEnergy
  obtain ⟨Centropy, hCentropy, hke'⟩ := hke
  have hkeAll : KineticEntropyStatement := ⟨Centropy, hCentropy, hke'⟩
  obtain ⟨Cmask, hmask, hmask'⟩ := hmasks
  obtain ⟨a, B, E, ha, hB, hE, hsh⟩ :=
    hshell hretainCell hretainClose (Cins+5/4) Cmask Centropy
      (by linarith) hmask hCentropy hmask' hke'
  obtain ⟨a', B', E', ha', _, _, _, hav⟩ := haverage a B E Cmask ha hB hE hmask
  obtain ⟨C, hC, hsq⟩ := hsquare hlattice W.AFD.ScalarSquareStatement_holds a' B' E' ha'
  have ha0 : 2 ≤ s.alpha0 := hs.1.1
  have hb : 0 < s.b := hs.1.2.2.2.2.2.1
  have hb1 : s.b < 1 := hs.1.2.2.2.2.2.2.1
  obtain ⟨Dnum, _, hnum⟩ :=
    W.THW049.TemperatureThresholdStatement_holds s.alpha0 Centropy Cf Ccut s.b
      ha0 hCentropy hf hcut hb hb1
  obtain ⟨_, Dpos, _, _, hpositive⟩ := hRemoval hFK hTR hSSA s hs
  let D0 := max 3 (max Dpos Dnum)
  refine ⟨Real.exp 1*C, D0, mul_pos (Real.exp_pos _) hC,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro q hq
  have hq3 : SUPT.InRange s 3 q := SUPT.inRange_mono s (le_max_left _ _) q hq
  have hqp : SUPT.InRange s Dpos q :=
    SUPT.inRange_mono s ((le_max_left _ _).trans (le_max_right _ _)) q hq
  obtain ⟨hp, haw, htw⟩ := W.AFD.ParameterDictionaryStatement_holds s hs q hq3
  have hD : Dnum ≤ density (energy q) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hq.2.2.2.2.2.1
  have htmp := hnum (energy q) .logarithmic hp haw hD htw
  have hreg : Fix2.THM1.insertionRegimeV2 (energy q) Ccut :=
    ⟨hp, htmp.2.1.2.1, hcut, htmp.2.2.2.2,
      W.THW051.TorusOrbitalSupplyStatement_holds (energy q) hp (SUPT.length q) rfl⟩
  have hn : Thermal.Energy.NonzeroSectorsStatement (energy q) :=
    W.AFD.NonzeroSectorsStatement_holds (energy q) Ccut hreg hconstants
      W.THW039.RmsSymmetrizationStatement_holds
  obtain ⟨e, he⟩ := hweak W.AFD.TorusJetDictionaryStatement_holds q hp hp.1
  obtain ⟨d, hd, h0⟩ := W.AFD.basis_of_weak q e he (hminmax q hp e)
  obtain ⟨Cheat, hCheat, hcomparison⟩ := hheat
  have hheatAll : HeatComparisonStatement := ⟨Cheat, hCheat, hcomparison⟩
  have hheat' : HeatSummabilityStatement (energy q) :=
    Fix2.THM1.heatSummability_v2 (energy q) hp.1 hp.2.2.2.1
      ⟨d, hd⟩ ⟨Cheat, hcomparison (energy q) hp.1 hp.2.2.2.1⟩
  have hmoment := W.F2TA004.weightedMinmaxHeat_from_heatComparison
    (energy q) d hp.1 hp.2.2.2.1 hd hheatAll
  have hg : Thermal.Energy.GibbsStateStatement (energy q) d :=
    hgibbs hkeAll q d hp hd h0 hheat' hmoment
  have heq : Thermal.Energy.GibbsEqualityStatement (energy q) d :=
    hequality q d hp hd h0
  have hratio := Fix2.THM1.frameRatio_v2 (energy q) Cins Cf hp
    (hframe (energy q) hreg) (htrace q) (hperm hFK hTR q)
  have hinc := Fix2.THM1.rawIncrement_from_partition_v2 (energy q) Cins Cf
    hp hf hn hheat' hratio (Fix2.THM1.insertionPartition_v2 (energy q) Cins Cf)
  have hupper := upper_from_raw (energy q) Cins Cf htmp.2.1.2.1 hinc htmp.2.2.2.1
  have hout := W.AFD.OutsideDecrementStatement_holds (energy q) (Cins+5/4) hupper
  have hdom : Thermal.Spatial.ColorDomainStatement (energy q) :=
    Fix2.THM1.colorDomain_assembly_v2 (energy q) hp.1
      (hspectral W.AFD.ColorIsometryStatement_holds
        W.AFD.DensitySpectralizationStatement_holds q hp) (hdomain hkeAll q hp)
  have hcolor := Thermal.Spatial.twoColor_assembly (energy q) hp.2.2.2.1.le hdom
    (W.AFD.colorEnergy_of_balances hkinetic hfield q hp)
    (hentropy hSSA W.AFD.ColorIsometryStatement_holds q hp hdom)
  have hshell' := hsh q s.b htmp.2.1 hout hn hheat' (hvariation q hp) hcolor
    (W.AFD.ColorCountStatement_holds (energy q)) W.AFD.CellEnergyStatement_holds
      W.AFD.NearEnergyStatement_holds
  have hav' := hav (energy q) s.b htmp.2.1 hshell'
  have hobs' := hobs hkeAll q hp hp.1
  have hpen := Thermal.Spatial.penalty_assembly (energy q) d s.b a' B' E' C
    hobs' hav' (hsq (energy q) hp htmp.2.1.2.2.1)
  have hden := Thermal.Spatial.density_from_penalty (energy q) d s.b a' C
    hp.2.2.1 ha'.le hb hg heq hn hobs' hpen
  refine ⟨(hpositive q hqp).1, ?_⟩
  apply W.AFD.transfer_density hcell q hq.1 d (Real.exp 1*C) ?_ hden
  intro J hJ W hW
  exact hlaw SFLean.Full.W.AFD.ConfigurationLawStatement_holds hrows hconv hFK hTR
    q hp d hd h0 hheat' hg J hJ
    (hn J (by change J ≤ 2*q.N; omega)) W hW

end SFLean.Full.Contrib.AFD
