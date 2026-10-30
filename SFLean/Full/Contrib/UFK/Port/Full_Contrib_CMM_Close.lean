module

public import SFLean.Full.Contrib.CMM.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_Comparison
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_Dict
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_OperatorLeaves
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CMM


set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators
open Thermal.Slab

theorem P_Contrib_CMM_markedMoment_of_leaves
    (hcommon : _root_.SFLean.Full.Contrib.CMM.CommonSlabDictionaryStatement)
    (hmaximum : _root_.SFLean.Full.Thermal.Slab.GaussianMaximumStatement)
    (hfinite : _root_.SFLean.Full.Thermal.Slab.ExitCountFiniteStatement) (hdet : _root_.SFLean.Full.Thermal.Slab.DeterministicMarkovStatement)
    (hadapt : _root_.SFLean.Full.Thermal.Slab.ExitStopAdaptedStatement)
    (hgrid : _root_.SFLean.Full.Thermal.Slab.GridMarkovFromDeterministicStatement) (hlimit : _root_.SFLean.Full.Thermal.Slab.ExitMarkovFromGridStatement)
    (hlaplace : _root_.SFLean.Full.Contrib.CMM.ExitLaplaceReductionStatement) (hbin : _root_.SFLean.Full.Contrib.CMM.BinGeometryReductionStatement)
    (hexit : _root_.SFLean.Full.Contrib.CMM.ExitKernelSelectionStatement) (hrare : _root_.SFLean.Full.Contrib.CMM.RareKernelSelectionStatement)
    (htube : _root_.SFLean.Full.Contrib.CMM.TubeSelectionStatement) (hinterpolate : _root_.SFLean.Full.Contrib.CMM.InterpolationReductionStatement)
    (hcover : _root_.SFLean.Full.Contrib.CMM.NeighborhoodCoverSupplyStatement)
    (horiginal : SFLean.Full.Contrib.UFK.P_Contrib_CMM_OriginalSpectrumStatement) (hsector : _root_.SFLean.Full.Contrib.CMM.SectorSpectrumStatement)
    (hFKdict : SFLean.Full.Contrib.UFK.P_Contrib_CMM_SectorFKDictionaryStatement) (htrace : _root_.SFLean.Full.Contrib.CMM.OriginalTraceDictionaryStatement)
    (hmaps : _root_.SFLean.Full.Contrib.CMM.ColorMapsStatement) (hcolor : _root_.SFLean.Full.Contrib.CMM.ColorSpectrumStatement)
    (hgradient : _root_.SFLean.Full.Contrib.CMM.GradientOperatorStatement) (hproduct : _root_.SFLean.Full.Contrib.CMM.WeakProductStatement)
    (htilt : _root_.SFLean.Full.Contrib.CMM.TiltedSpectrumStatement) (hrealize : _root_.SFLean.Full.Contrib.CMM.ProductRealizationStatement)
    (hloop : SFLean.Full.Contrib.UFK.P_Contrib_CMM_TiltedLoopTraceStatement)
    (hfieldbound : _root_.SFLean.Full.Fix2.THM2.ColorFieldBoundStatementV2)
    (henvelope : _root_.SFLean.Full.Contrib.CMM.FieldEnvelopeStatement) (hexpect : _root_.SFLean.Full.Contrib.CMM.FieldExpectationStatement)
    (hderivative : _root_.SFLean.Full.Contrib.CMM.FieldDerivativeSupplyStatement)
    (henumerate : _root_.SFLean.Full.Contrib.CMM.OccupationEnumerationStatement) (hfactor : _root_.SFLean.Full.Contrib.CMM.OccupationFactorizationStatement)
    (hheat : _root_.SFLean.Full.Contrib.CMM.AuxiliaryHeatTraceStatement) (hcanonical : _root_.SFLean.Full.Contrib.CMM.CanonicalCycleStatement)
    (hindex : _root_.SFLean.Full.Contrib.CMM.CycleIndexStatement) (hexponential : _root_.SFLean.Full.Contrib.CMM.GrandExponentialStatement)
    (hseries : _root_.SFLean.Full.Contrib.CMM.CycleSeriesBoundStatement) : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_MarkedMomentStatement := by
  intro hFK hremove hdensity hfree hlaw s hs
  have hprob := _root_.SFLean.Full.W.AMM.FreeLawProbabilityStatement_holds
  obtain ⟨Ci, Di, hCi, _, hrem⟩ := hremove hFK s hs.1.1
  obtain ⟨Cd, Dd, hCd, _, hden⟩ := hdensity hFK hremove s hs.1.1
  obtain ⟨Dl, _, hslab⟩ := hlaw hFK s hs
  obtain ⟨m0, hm0, hgap⟩ := _root_.SFLean.Full.Fix2.THM2.selectGapBase (_root_.SFLean.Full.Contrib.SUPT.spatial s) Ci
  have hstrong := _root_.SFLean.Full.Thermal.Slab.strongMarkovExit_assembly hprob hdet hadapt
    _root_.SFLean.Full.W.AMM.ExitStopApproximationStatement_holds hgrid hlimit
  have hLap := hlaplace hprob hmaximum hstrong
  have hBin := hbin hfinite
  have hlocal := hinterpolate hBin hLap hmaximum hexit hrare htube (_root_.SFLean.Full.Contrib.SUPT.spatial s) (hfree s hs.1.1)
  obtain ⟨k₀, hk₀, hkm0, _, hker₀⟩ := _root_.SFLean.Full.Fix2.THM2.selectKernelV2 (_root_.SFLean.Full.Contrib.SUPT.spatial s)
    (_root_.SFLean.Full.W.AMM.spatial_ranges hs.1) hs.1.1.2.1 m0 hm0 hlocal hBin
  let D := _root_.Max.max 3 (_root_.Max.max Di (_root_.Max.max Dd Dl))
  let k := _root_.SFLean.Full.Contrib.AMM.raiseFloor k₀ D
  have hk : _root_.SFLean.Full.Thermal.Slab.kernelConstantsValid k := _root_.SFLean.Full.Contrib.AMM.raiseFloor_valid k₀ D hk₀
  have hker : _root_.SFLean.Full.Thermal.Slab.MarkedKernelStatement (_root_.SFLean.Full.Contrib.SUPT.spatial s) k := _root_.SFLean.Full.Contrib.AMM.raiseFloor_marked _ k₀ D hker₀
  obtain ⟨Cm, hCm, hideal⟩ := _root_.SFLean.Full.Contrib.CMM.ideal_bound hheat hcanonical hindex hexponential hseries
  obtain ⟨C0, hC0, hWbound⟩ := hfieldbound
  let C := _root_.Max.max (100000000*Cd) Cm
  have hC : 0 < C := _root_.lt_of_lt_of_le hCm (_root_.le_max_right _ _)
  refine ⟨k, C, C0, hk, hC, hC0, ?_⟩
  intro q hq hscale hfloor E lam A hlam hsmall
  have hD : D ≤ _root_.SFLean.Full.Contrib.SUPC.density q := (_root_.le_max_right _ _).trans hfloor
  have hDi : _root_.SFLean.Full.Contrib.SUPC.InRange s Di q := _root_.SFLean.Full.Contrib.CMM.inRange_floor hq
    ((_root_.le_max_left Di _).trans ((_root_.le_max_right 3 _).trans hD))
  have hDd : _root_.SFLean.Full.Contrib.SUPC.InRange s Dd q := _root_.SFLean.Full.Contrib.CMM.inRange_floor hq
    ((_root_.le_max_left Dd _).trans ((_root_.le_max_right Di _).trans ((_root_.le_max_right 3 _).trans hD)))
  have hDl : _root_.SFLean.Full.Contrib.SUPC.InRange s Dl q := _root_.SFLean.Full.Contrib.CMM.inRange_floor hq
    ((_root_.le_max_right Dd _).trans ((_root_.le_max_right Di _).trans ((_root_.le_max_right 3 _).trans hD)))
  obtain ⟨hZ, hremq⟩ := hrem q hDi
  obtain ⟨_, hdenq⟩ := hden q hDd
  have hpart := _root_.SFLean.Full.Fix2.THM2.canonicalPositivity_partition (_root_.SFLean.Full.Contrib.SUPC.native q) hZ
  have hthermal : _root_.SFLean.Full.Thermal.Slab.ThermalInputsStatement (_root_.SFLean.Full.Contrib.SUPT.spatial s) k C (_root_.SFLean.Full.Contrib.SUPC.native q) := by
    apply _root_.SFLean.Full.Fix2.THM2.thermalInputsV2 (_root_.SFLean.Full.Contrib.SUPT.spatial s) k Ci Cd C hCi hCd
    · change Ci*(2*s.alpha0)+1 ≤ k₀.m0/4
      simpa only [hkm0, _root_.SFLean.Full.Contrib.SUPT.spatial] using hgap
    · exact _root_.le_max_left _ _
    · exact hZ
    · exact hdenq
    · exact hremq
  have hqbasic := _root_.SFLean.Full.Contrib.SUPC.native_basic s hs.1 q hq
  by_cases hA : A.Nonempty
  · have hnative : _root_.SFLean.Full.Thermal.Slab.markedMoment (_root_.SFLean.Full.Contrib.SUPT.spatial s) (_root_.SFLean.Full.Contrib.SUPC.native q) E A lam ≤
        _root_.ENNReal.ofReal (_root_.Real.exp (_root_.SFLean.Full.Thermal.Slab.momentCost k (_root_.SFLean.Full.Contrib.SUPC.native q) E lam C A)) := by
      rw [_root_.SFLean.Full.W.AMM.MomentTruncationStatement_holds (_root_.SFLean.Full.Contrib.SUPT.spatial s) _ E A lam hlam]
      apply _root_.iSup_le
      intro n
      let a : _root_.SFLean.Full.Contrib.CMM.Application := ⟨_root_.SFLean.Full.Contrib.SUPT.spatial s, k, _root_.SFLean.Full.Contrib.SUPC.native q, E, A, lam, n⟩
      have ha : a.Valid := _root_.SFLean.Full.Contrib.CMM.application_valid s hs q hq k hk hscale hfloor hpart E lam hlam A hA n
      have hW : _root_.SFLean.Full.Thermal.Slab.boundedField (_root_.SFLean.Full.Contrib.SUPC.native q).geometry (_root_.SFLean.Full.Contrib.CMM.field a) :=
        hWbound (_root_.SFLean.Full.Contrib.SUPT.spatial s) k hk C0 _root_.le_rfl (_root_.SFLean.Full.Contrib.SUPC.native q) E lam A n
          hqbasic hA hlam hsmall
      have hfield := _root_.SFLean.Full.W.CMM.FieldIntegrationStatement_holds a ha C hthermal hW (hderivative (_root_.SFLean.Full.Contrib.SUPC.native q) hqbasic hZ)
        (fun J hJ u hu => (hexpect hcover henvelope a ha C hthermal hW J hJ u hu).2)
      have hratio := _root_.SFLean.Full.Contrib.CMM.colored_ratio a ha C hC.le hthermal hW
        (fun Ci hCi => _root_.SFLean.Full.W.CMM.CanonicalPaymentStatement_holds
          _root_.SFLean.Full.W.CMM.TimePotentialBoundStatement_holds a ha Ci hCi)
        hfield (hideal C (_root_.le_max_right _ _) a ha) hsmall
      have hcmp := SFLean.Full.Contrib.UFK.P_Contrib_CMM_truncated_comparison hFK horiginal hsector hFKdict htrace hmaps hcolor
        hgradient hproduct htilt hrealize _root_.SFLean.Full.W.CMM.NativeProductTraceStatement_holds
        hloop henumerate hfactor a ha hker hW
      apply hcmp.trans
      have ht : 0 < _root_.SFLean.Full.Thermal.Slab.delta (_root_.SFLean.Full.Contrib.SUPC.native q) := _root_.mul_pos (by norm_num) q.t.property
      have hp := _root_.ENNReal.rpow_le_rpow hratio (_root_.mul_nonneg ht.le q.T.property.le)
      exact hp.trans_eq (_root_.SFLean.Full.Thermal.Slab.powerCancellation k (_root_.SFLean.Full.Contrib.SUPC.native q) E lam C
        A q.T.property q.t.property)
    have hmeasure : _root_.SFLean.Full.Thermal.Slab.purifiedPaths (_root_.SFLean.Full.Contrib.SUPC.native q) = _root_.SFLean.Full.Contrib.SUPC.slab q := by
      rw [_root_.SFLean.Full.W.F2SAN006.purifiedPaths_eq_commonPaths _ hqbasic (_root_.SFLean.Full.Contrib.SUPC.region_open q hq.1)]
      exact hcommon s hs q hq
    rw [← hmeasure]
    have hdictionary := _root_.SFLean.Full.W.CMM.StatisticDictionaryStatement_holds s hs q hq hscale E A
    have hn := hnative
    simp only [_root_.SFLean.Full.Thermal.Slab.markedMoment, _root_.SFLean.Full.Thermal.Slab.momentCost, _root_.SFLean.Full.Contrib.SUPC.native_density] at hn
    dsimp only [_root_.SFLean.Full.Contrib.SUPC.native] at hdictionary hn ⊢
    simpa only [hdictionary] using hn
  · have hA0 : A = ∅ := _root_.Finset.not_nonempty_iff_eq_empty.mp hA
    let : _root_.MeasureTheory.IsProbabilityMeasure (_root_.SFLean.Full.Contrib.SUPC.slab q) := (hslab q hDl).2.2.1
    simp [hA0, _root_.SFLean.Full.Contrib.SUPC.statistic]

end SFLean.Full.Contrib.UFK
