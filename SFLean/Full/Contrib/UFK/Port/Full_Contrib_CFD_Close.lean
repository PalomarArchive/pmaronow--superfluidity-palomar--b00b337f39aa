module

public import SFLean.Full.Contrib.CFD.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD_Dict
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD_Thermal
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CFD


open MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy

theorem P_Contrib_CFD_fieldDensity_of_leaves
    (hcore : _root_.SFLean.Full.Contrib.CFD.ContainerCoreStatement) (hweak : _root_.SFLean.Full.Contrib.CFD.WeakBasisStatement)
    (hrows : SFLean.Full.Contrib.UFK.P_Contrib_CFD_FieldRowsStatement) (hconv : SFLean.Full.Contrib.UFK.P_Contrib_CFD_FieldConvolutionStatement)
    (hlaw : _root_.SFLean.Full.Contrib.CFD.FieldGibbsLawStatement) (hheat : _root_.SFLean.Full.Contrib.CFD.HeatComparisonStatement)
    (hke : _root_.SFLean.Full.Contrib.CFD.KineticEntropyStatement) (hgibbs : _root_.SFLean.Full.Contrib.CFD.GibbsStateStatement)
    (hequality : _root_.SFLean.Full.Contrib.CFD.GibbsEqualityStatement) (hvariation : _root_.SFLean.Full.Contrib.CFD.GibbsVariationStatement)
    (hinsert : _root_.SFLean.Full.Contrib.CFD.NormalizedInsertionStatement) (hframeEnergy : _root_.SFLean.Full.Contrib.CFD.FrameEnergyStatement)
    (hframes : _root_.SFLean.Full.Contrib.CFD.FourierFrameStatement) (htrace : _root_.SFLean.Full.Contrib.CFD.FrameTraceStatement)
    (hperm : SFLean.Full.Contrib.UFK.P_Contrib_CFD_PositivePermutationStatement) (hspectral : _root_.SFLean.Full.Contrib.CFD.ColorSpectralStatement)
    (hdomain : _root_.SFLean.Full.Contrib.CFD.ColorDomainStatement) (hkinetic : _root_.SFLean.Full.Contrib.CFD.ColorKineticStatement)
    (hfield : _root_.SFLean.Full.Contrib.CFD.ColorFieldStatement) (hentropy : _root_.SFLean.Full.Contrib.CFD.ColorEntropyStatement)
    (hmasks : _root_.SFLean.Full.Contrib.CFD.ShellMasksStatement) (hretainCell : _root_.SFLean.Full.Contrib.CFD.ColorCellRetentionStatement)
    (hretainClose : _root_.SFLean.Full.Contrib.CFD.ColorCloseRetentionStatement) (hobs : _root_.SFLean.Full.Contrib.CFD.SpatialObservablesStatement)
    (hshell : _root_.SFLean.Full.Contrib.CFD.ShellEstimateStatement) (haverage : _root_.SFLean.Full.Contrib.CFD.ShellAveragingStatement)
    (hlattice : _root_.SFLean.Full.Contrib.CFD.LatticeWeightsStatement) (hsquare : _root_.SFLean.Full.Contrib.CFD.ExpectedSquareStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_SUPC_FieldDensityStatement := by
  intro hFK hRemoval s hs
  obtain ⟨Ccut, Cins, Cf, hcut, hins, hf, hconstants, _, hframe⟩ :=
    hframes hinsert hframeEnergy
  obtain ⟨Centropy, hCentropy, hke'⟩ := hke
  have hkeAll : _root_.SFLean.Full.Contrib.CFD.KineticEntropyStatement := ⟨Centropy, hCentropy, hke'⟩
  obtain ⟨Cmask, hmask, hmask'⟩ := hmasks
  obtain ⟨a, B, E, ha, hB, hE, hsh⟩ :=
    hshell hretainCell hretainClose (Cins+5/4) Cmask Centropy
      (by linarith) hmask hCentropy hmask' hke'
  obtain ⟨a', B', E', ha', _, _, _, hav⟩ := haverage a B E Cmask ha hB hE hmask
  obtain ⟨C, hC, hsq⟩ := hsquare hlattice _root_.SFLean.Full.W.CFD.ScalarSquareStatement_holds a' B' E' ha'
  have ha0 : 2 ≤ s.alpha0 := hs.1.1
  have hb : 0 < s.b := hs.1.2.2.2.2.2.1
  have hb1 : s.b < 1 := hs.1.2.2.2.2.2.2.1
  obtain ⟨Dnum, _, hnum⟩ :=
    _root_.SFLean.Full.W.THW049.TemperatureThresholdStatement_holds s.alpha0 Centropy Cf Ccut s.b
      ha0 hCentropy hf hcut hb hb1
  obtain ⟨_, Dpos, _, _, hpositive⟩ := hRemoval hFK s hs
  let D0 := _root_.Max.max 3 (_root_.Max.max Dpos Dnum)
  refine ⟨_root_.Real.exp 1*C, D0, _root_.mul_pos (_root_.Real.exp_pos _) hC,
    _root_.lt_of_lt_of_le (by norm_num) (_root_.le_max_left _ _), ?_⟩
  intro q hq
  have hq3 : _root_.SFLean.Full.Contrib.SUPC.InRange s 3 q := _root_.SFLean.Full.Contrib.SUPC.inRange_mono s (_root_.le_max_left _ _) q hq
  have hqp : _root_.SFLean.Full.Contrib.SUPC.InRange s Dpos q :=
    _root_.SFLean.Full.Contrib.SUPC.inRange_mono s ((_root_.le_max_left _ _).trans (_root_.le_max_right _ _)) q hq
  obtain ⟨hp, haw, htw⟩ := _root_.SFLean.Full.W.CFD.ParameterDictionaryStatement_holds s hs q hq3
  have hD : Dnum ≤ _root_.SFLean.Full.Thermal.Energy.density (_root_.SFLean.Full.Contrib.CFD.energy q) := by
    rw [_root_.SFLean.Full.W.CFD.energy_density]
    exact ((_root_.le_max_right _ _).trans (_root_.le_max_right _ _)).trans hq.2.2.2.2.2.1
  have htmp := hnum (_root_.SFLean.Full.Contrib.CFD.energy q) .logarithmic hp haw hD htw
  have hreg : _root_.SFLean.Full.Fix2.THM1.insertionRegimeV2 (_root_.SFLean.Full.Contrib.CFD.energy q) Ccut :=
    ⟨hp, htmp.2.1.2.1, hcut, htmp.2.2.2.2, _root_.SFLean.Full.W.CFD.VolumeOrbitalStatement_holds q hq.1⟩
  have hn : _root_.SFLean.Full.Thermal.Energy.NonzeroSectorsStatement (_root_.SFLean.Full.Contrib.CFD.energy q) :=
    _root_.SFLean.Full.W.CFD.NonzeroSectorsStatement_holds (_root_.SFLean.Full.Contrib.CFD.energy q) Ccut hreg hconstants
      _root_.SFLean.Full.W.THW039.RmsSymmetrizationStatement_holds
  obtain ⟨e, he⟩ := hweak (_root_.SFLean.Full.Contrib.CFD.energy q) hp hp.1
  obtain ⟨d, hd, h0⟩ := _root_.SFLean.Full.W.CFD.basis_of_weak (_root_.SFLean.Full.Contrib.CFD.energy q) e he
    (_root_.SFLean.Full.W.CFD.MinmaxIdentificationStatement_holds (_root_.SFLean.Full.Contrib.CFD.energy q) e)
  obtain ⟨Cheat, hCheat, hcomparison⟩ := hheat
  have hheatAll : _root_.SFLean.Full.Contrib.CFD.HeatComparisonStatement := ⟨Cheat, hCheat, hcomparison⟩
  have hheat' : _root_.SFLean.Full.Thermal.Energy.HeatSummabilityStatement (_root_.SFLean.Full.Contrib.CFD.energy q) :=
    _root_.SFLean.Full.Fix2.THM1.heatSummability_v2 (_root_.SFLean.Full.Contrib.CFD.energy q) hp.1 hp.2.2.2.1
      ⟨d, hd⟩ ⟨Cheat, hcomparison (_root_.SFLean.Full.Contrib.CFD.energy q) hp.1 hp.2.2.2.1⟩
  have hmoment := _root_.SFLean.Full.W.F2TA004.weightedMinmaxHeat_from_heatComparison
    (_root_.SFLean.Full.Contrib.CFD.energy q) d hp.1 hp.2.2.2.1 hd hheatAll
  have hg : _root_.SFLean.Full.Thermal.Energy.GibbsStateStatement (_root_.SFLean.Full.Contrib.CFD.energy q) d :=
    hgibbs hkeAll (_root_.SFLean.Full.Contrib.CFD.energy q) d hp hd h0 hheat' hmoment
  have heq : _root_.SFLean.Full.Thermal.Energy.GibbsEqualityStatement (_root_.SFLean.Full.Contrib.CFD.energy q) d :=
    hequality (_root_.SFLean.Full.Contrib.CFD.energy q) d hp hd h0
  have hratio := _root_.SFLean.Full.Fix2.THM1.frameRatio_v2 (_root_.SFLean.Full.Contrib.CFD.energy q) Cins Cf hp
    (hframe (_root_.SFLean.Full.Contrib.CFD.energy q) hreg) (htrace (_root_.SFLean.Full.Contrib.CFD.energy q)) (hperm hFK hcore q)
  have hinc := _root_.SFLean.Full.Fix2.THM1.rawIncrement_from_partition_v2 (_root_.SFLean.Full.Contrib.CFD.energy q) Cins Cf
    hp hf hn hheat' hratio (_root_.SFLean.Full.Fix2.THM1.insertionPartition_v2 (_root_.SFLean.Full.Contrib.CFD.energy q) Cins Cf)
  have hupper := _root_.SFLean.Full.Thermal.Energy.upper_from_raw (_root_.SFLean.Full.Contrib.CFD.energy q) Cins Cf htmp.2.1.2.1 hinc htmp.2.2.2.1
  have hout := _root_.SFLean.Full.W.CFD.OutsideDecrementStatement_holds (_root_.SFLean.Full.Contrib.CFD.energy q) (Cins+5/4) hupper
  have hdom : _root_.SFLean.Full.Thermal.Spatial.ColorDomainStatement (_root_.SFLean.Full.Contrib.CFD.energy q) :=
    _root_.SFLean.Full.Fix2.THM1.colorDomain_assembly_v2 (_root_.SFLean.Full.Contrib.CFD.energy q) hp.1
      (hspectral _root_.SFLean.Full.W.CFD.ColorIsometryStatement_holds _root_.SFLean.Full.W.CFD.DensitySpectralizationStatement_holds
        (_root_.SFLean.Full.Contrib.CFD.energy q) hp) (hdomain hkeAll (_root_.SFLean.Full.Contrib.CFD.energy q) hp)
  have hcolor := _root_.SFLean.Full.Thermal.Spatial.twoColor_assembly (_root_.SFLean.Full.Contrib.CFD.energy q) hp.2.2.2.1.le hdom
    (_root_.SFLean.Full.W.CFD.colorEnergy_of_balances hkinetic hfield (_root_.SFLean.Full.Contrib.CFD.energy q) hp)
    (hentropy _root_.SFLean.Full.Contrib.SUPC.entropySSA _root_.SFLean.Full.W.CFD.ColorIsometryStatement_holds (_root_.SFLean.Full.Contrib.CFD.energy q) hp hdom)
  have hshell' := hsh (_root_.SFLean.Full.Contrib.CFD.energy q) s.b htmp.2.1 hout hn hheat' (hvariation (_root_.SFLean.Full.Contrib.CFD.energy q) hp)
    hcolor (_root_.SFLean.Full.W.CFD.ColorCountStatement_holds (_root_.SFLean.Full.Contrib.CFD.energy q)) _root_.SFLean.Full.W.CFD.CellEnergyStatement_holds
      _root_.SFLean.Full.W.CFD.NearEnergyStatement_holds
  have hav' := hav (_root_.SFLean.Full.Contrib.CFD.energy q) s.b htmp.2.1 hshell'
  have hobs' := hobs hkeAll (_root_.SFLean.Full.Contrib.CFD.energy q) hp hp.1
  have hpen := _root_.SFLean.Full.Thermal.Spatial.penalty_assembly (_root_.SFLean.Full.Contrib.CFD.energy q) d s.b a' B' E' C hobs' hav'
    (hsq (_root_.SFLean.Full.Contrib.CFD.energy q) hp htmp.2.1.2.2.1)
  have hden := _root_.SFLean.Full.Thermal.Spatial.density_from_penalty (_root_.SFLean.Full.Contrib.CFD.energy q) d s.b a' C
    hp.2.2.1 ha'.le hb hg heq hn hobs' hpen
  refine ⟨(hpositive q hqp).1, ?_⟩
  apply _root_.SFLean.Full.W.CFD.transfer_density q d (_root_.Real.exp 1*C) ?_ hden
  intro J hJ W hW
  have hW' : _root_.SFLean.Full.Thermal.Slab.boundedField (_root_.SFLean.Full.Contrib.CFD.physical (_root_.SFLean.Full.Contrib.CFD.energy q)).geometry W := by
    simpa only [_root_.SFLean.Full.W.CFD.physical_geometry] using hW
  have hh := hlaw (_root_.SFLean.Full.Contrib.CFD.energy q) hp d hd h0 hheat' hg (hrows hFK hcore q hp d hd hheat')
    (hconv hFK q hp) (_root_.SFLean.Full.W.CFD.ConfigurationLawStatement_holds (_root_.SFLean.Full.Contrib.CFD.energy q))
    J hJ (hn J (by change J ≤ 2*q.N; omega)) W hW'
  have he : _root_.SFLean.Full.Thermal.Slab.fieldEquilibrium (_root_.SFLean.Full.Contrib.CFD.physical (_root_.SFLean.Full.Contrib.CFD.energy q)) J W =
      _root_.SFLean.Full.Thermal.Slab.fieldEquilibrium (_root_.SFLean.Full.Contrib.SUPC.native q) J W := by
    rw [_root_.SFLean.Full.W.CFD.physical_native]
    rfl
  exact hh.trans he

end SFLean.Full.Contrib.UFK
