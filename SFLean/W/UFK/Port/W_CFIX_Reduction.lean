module

public import SFLean.W.CFIX.Reduction
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFIX_Model
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals
public import SFLean.W.UFK.Port.W_CFIX_Permutation

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CFIX


open MeasureTheory Set
open scoped ENNReal BigOperators Topology
open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CFIX
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Every remaining input is a spectral, localization, tilt, or literal-law lemma. -/
theorem P_W_CFIX_spatialCalibration_of_leaves_v3
    (hweak : _root_.SFLean.Full.Contrib.CCAL.WeakBasisStatement)
    (hheat : _root_.SFLean.Full.Contrib.CCAL.HeatComparisonStatement)
    (hstate : _root_.SFLean.Full.Contrib.CCAL.GibbsStateStatement) (heq : _root_.SFLean.Full.Contrib.CCAL.GibbsEqualityStatement)
    (hinsertion : _root_.SFLean.Full.Contrib.CCAL.NormalizedInsertionStatement)
    (hframes : _root_.SFLean.Full.Contrib.CCAL.FourierFramesStatement) (hnonzero : _root_.SFLean.Full.Contrib.CCAL.NonzeroSectorsStatement)
    (htrace : _root_.SFLean.Full.Contrib.CCAL.InsertionTraceStatement)
    (hkernel : SFLean.Full.Contrib.UFK.P_Contrib_CFIX_ContainerKernelStatementV3) (hsymmetricTrace : _root_.SFLean.Full.Contrib.CCAL.SymmetricTraceStatement)
    (hdistinguishedTrace : _root_.SFLean.Full.Contrib.CCAL.DistinguishedTraceStatement)
    (hone : _root_.SFLean.Full.Contrib.CCAL.OneParticleHeatStatement) (hgrand : _root_.SFLean.Full.Contrib.CCAL.IdealGrandStatement)
    (hentropy : _root_.SFLean.Full.Contrib.CCAL.EntropyFromGrandStatement) (hmarginals : _root_.SFLean.Full.Contrib.CCAL.CoordinateMarginalsStatement)
    (hssaCoordinate : _root_.SFLean.Full.Contrib.CCAL.CoordinateSSAStatement) (hent : _root_.SFLean.Full.Contrib.CCAL.MarginalEntropyStatement)
    (hcount : _root_.SFLean.Full.Contrib.CCAL.DenseCellCountStatement) (hgrid : _root_.SFLean.Full.Contrib.CCAL.GridCellEnergyStatement)
    (hsparse : _root_.SFLean.Full.Contrib.CCAL.SparseMassStatement) (hdense : _root_.SFLean.Full.Contrib.CCAL.DenseEnergyStatement)
    (hnormalize : _root_.SFLean.Full.Contrib.CCAL.BulkOrbitalNormalizationStatement)
    (hjet : _root_.SFLean.Full.Contrib.CFIX.ContainerJetDictionaryStatementV3)
    (hlabelled : _root_.SFLean.Full.Contrib.CFIX.LabelledContainerJetDictionaryStatementV3)
    (hprofiles : _root_.SFLean.Full.Contrib.CCAL.RemovalProfilesStatement)
    (horbitals : _root_.SFLean.Full.Contrib.CCAL.FillingOrbitalsStatement) (hfill : _root_.SFLean.Full.Contrib.CCAL.FillingVectorsStatement)
    (hmap : _root_.SFLean.Full.Contrib.CCAL.FillingMapStatement)
    (hcolorSpectral : _root_.SFLean.Full.Contrib.CCAL.ColorSpectralizationStatement)
    (hcolorDomain : _root_.SFLean.Full.Contrib.CCAL.ColorMarginalDomainsStatement) (hcolorEnergy : _root_.SFLean.Full.Contrib.CCAL.ColorEnergyStatement)
    (hcolorEntropy : _root_.SFLean.Full.Contrib.CCAL.ColorEntropyStatement)
    (hshort : _root_.SFLean.Full.Contrib.CCAL.ShortageLocalizationStatement)
    (hhalf : _root_.SFLean.Full.Contrib.CCAL.HalfKernelStatement) (hstates : _root_.SFLean.Full.Contrib.CCAL.TiltStatesStatement) (hdomains : _root_.SFLean.Full.Contrib.CCAL.TiltFiniteEnergyStatement)
    (hmultiplier : _root_.SFLean.Full.Contrib.CCAL.MultiplierDomainStatement)
    (hspectrum : _root_.SFLean.Full.Contrib.CCAL.SquareRootSpectrumStatement) (htiltEnergy : _root_.SFLean.Full.Contrib.CCAL.TiltEnergyStatement)
    (hsimple : _root_.SFLean.Full.Contrib.CCAL.SimpleMixtureStatement)
    (happroxStates : _root_.SFLean.Full.Contrib.CCAL.CompanionSimpleStatesStatement) (happroxLower : _root_.SFLean.Full.Contrib.CCAL.CompanionLowerSemicontinuityStatement)
    (hposition : _root_.SFLean.Full.Contrib.CCAL.TiltPositionStatement)
    (hdiff : _root_.SFLean.Full.Contrib.CCAL.ShortageDifferentialStatement)
    (hmasks : _root_.SFLean.Full.Contrib.CCAL.ShellMasksStatement) (hlattice : _root_.SFLean.Full.Contrib.CCAL.LatticeWeightsStatement)
    (hshell : _root_.SFLean.Full.Contrib.CCAL.ShellPenaltyStatement) (haverage : _root_.SFLean.Full.Contrib.CCAL.ShellAverageStatement)
    (hsquare : _root_.SFLean.Full.Contrib.CCAL.SquareCompletionStatement) (hobs : _root_.SFLean.Full.Contrib.CCAL.SpatialObservablesStatement)
    (hgradient : _root_.SFLean.Full.Contrib.CCAL.CloseGradientStatement) (hcloseTilt : _root_.SFLean.Full.Contrib.CCAL.CloseTiltStatement)
    (hlaw : SFLean.Full.Contrib.UFK.P_Contrib_CFIX_EquilibriumDictionaryStatementV3) :
    SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SpatialCalibrationStatement := by
  intro hfk _ _
  have hssa := _root_.SFLean.Full.Contrib.SUPC.entropySSA
  have hdpi := _root_.SFLean.Full.Contrib.SUPC.mixtureDPI
  have hglobal := _root_.SFLean.Full.W.CFIX.GlobalKineticStatement_holds
    (_root_.SFLean.Full.W.CFIX.VolumeKineticVectorStatement_holds hsparse hdense hcount hgrid)
  have hbasis := _root_.SFLean.Full.W.ACAL.basis_of_leaves hweak
    _root_.SFLean.Full.W.ACAL.MinmaxIdentificationStatement_holds
  have hke := hentropy (hgrand hone)
  have htrace := htrace hweak
  have hperm := SFLean.Full.W.UFK.P_W_CFIX_PositivePermutationStatementV3_holds
    hkernel hsymmetricTrace hdistinguishedTrace hlabelled hfk
  have hent := hent hke hmarginals (hssaCoordinate hssa)
  have hconstruct := _root_.SFLean.Full.W.ACAL.tiltConstruction_of_leaves hstates hdomains hke hmultiplier
  have happrox := _root_.SFLean.Full.W.ACAL.SimpleApproximationStatement_holds
    happroxStates happroxLower hposition hke
  have htiltEnergy := htiltEnergy (_root_.SFLean.Full.W.ACAL.WeakProductStatement_holds hmultiplier)
  have hdiff := hdiff hposition hhalf
  have hcloseTilt := hcloseTilt hposition hhalf
  have hobs := hobs hke hlattice
  have hshell := hshell hweak hmasks hke
  have haverage := haverage hlattice
  have hsquare := hsquare hlattice
  obtain ⟨Ccut, Cins, Cf, hCcut, hCins, hCf, hcut, _, hframe⟩ := hframes hinsertion
  obtain ⟨Ce, hCe, hKe⟩ := hke (1/2) (by norm_num)
  have hCinc : 0 < Cins+5/4 := by linarith
  have hcolor' := _root_.SFLean.Full.W.ACAL.TwoColorStatement_holds hke hcolorSpectral hcolorDomain
    hcolorEnergy hcolorEntropy hssa
  have hfill' := hfill horbitals ⟨Ccut/4, hcut⟩ _root_.SFLean.Full.W.THW039.RmsSymmetrizationStatement_holds
  obtain ⟨alowMin, alow, Clow, Dlow, hamin, halow, hClow, hDlow, hlow⟩ :=
    _root_.SFLean.Full.Contrib.ACAL.lowMoments_of_leaves (hprofiles _root_.SFLean.Full.W.ACAL.CentralBumpStatement_holds) hfill'
      (_root_.SFLean.Full.W.ACAL.FillingSpectrumStatement_holds hmap) (hshort hweak) hcolor' hke hdiff
      (Cins+5/4) hCinc
  obtain ⟨apenMin, a, B, E, C, hapenMin, ha, hB, hE, hC, hpen⟩ :=
    _root_.SFLean.Full.W.F2TA006.penaltyNodeFamily_of_estimates (Cins+5/4)
      (hshell (Cins+5/4)) haverage hsquare hobs hcolor' hCinc
  obtain ⟨C0, hC0, hcomparison⟩ := _root_.SFLean.Full.W.ACAL.CloseComparisonStatement_holds
  obtain ⟨Cgrad, hCgrad, hgradient⟩ := hgradient
  obtain ⟨bmax, hbmax, hbmax1, habsorb⟩ := _root_.SFLean.Full.W.ACAL.absorption_radius a Cgrad ha hCgrad
  let Bmean := 2*C/a+1
  have hBmean : 0 < Bmean := by dsimp [Bmean]; positivity
  have hmean : 2*C/a ≤ Bmean := by dsimp [Bmean]; linarith
  let z : _root_.SFLean.Full.Contrib.SUPT.SpatialBudget := ⟨_root_.Max.max (2*alowMin) apenMin, alow/4, bmax, (2*Bmean)*C0⟩
  refine ⟨z, ⟨?_, by dsimp [z]; positivity, hbmax, by dsimp [z]; positivity⟩, ?_⟩
  · exact hapenMin.trans (_root_.le_max_right _ _)
  · intro s hs hcompat
    have ha0 : 2 ≤ s.alpha0 := hs.1.1
    have hb : 0 < s.b := hs.1.2.2.2.2.2.1
    have hb1 : s.b < 1 := hs.1.2.2.2.2.2.2.1
    have htheta : 0 < s.theta := hs.1.2.2.2.1
    have halphaLow : 2*alowMin ≤ s.alpha0 :=
      (_root_.le_max_left _ _).trans hcompat.1
    have halphaPen : apenMin ≤ s.alpha0 :=
      (_root_.le_max_right _ _).trans hcompat.1
    obtain ⟨_, _, _, _, _, _, _, _, Dpen, hDpen, hpen'⟩ :=
      hpen s.alpha0 halphaPen s.b hb hb1
    let Csmall := _root_.Max.max Ccut Clow
    have hCsmall : 0 < Csmall := hCcut.trans_le (_root_.le_max_left _ _)
    obtain ⟨Dnum, hDnum, hnum⟩ := _root_.SFLean.Full.W.THW049.TemperatureThresholdStatement_holds
      s.alpha0 Ce Cf Csmall s.b ha0 hCe hCf hCsmall hb hb1
    let D0 := _root_.Max.max 3 (_root_.Max.max Dnum (_root_.Max.max Dpen (_root_.Max.max Dlow (64*s.alpha0+1))))
    have hD03 : 3 ≤ D0 := by simp [D0]
    have hDnum0 : Dnum ≤ D0 := by simp [D0, _root_.le_max_iff]
    have hDpen0 : Dpen ≤ D0 := by simp [D0, _root_.le_max_iff]
    have hDlow0 : Dlow ≤ D0 := by simp [D0, _root_.le_max_iff]
    have hDradius0 : 64*s.alpha0+1 ≤ D0 := by simp [D0, _root_.le_max_iff]
    let c := _root_.Min.min (alow/2) C0⁻¹
    have hc : 0 < c := _root_.lt_min (by positivity) (_root_.inv_pos.mpr hC0)
    refine ⟨c, D0, hc, _root_.lt_of_lt_of_le (by norm_num) hD03, ?_⟩
    intro q hq A hAtest
    let p := _root_.SFLean.Full.Contrib.CCAL.energyParameters q
    have hp : _root_.SFLean.Full.Thermal.Energy.parametersValid p := _root_.SFLean.Full.W.CCAL.energy_parameters_valid s hs D0 q hq
    have hden : _root_.SFLean.Full.Thermal.Energy.density p = _root_.SFLean.Full.Contrib.SUPC.density q := _root_.SFLean.Full.W.CCAL.energy_density q hq.1
    have hD : D0 ≤ _root_.SFLean.Full.Thermal.Energy.density p := hden.symm ▸ hq.2.2.2.2.2.1
    have haw : _root_.SFLean.Full.Thermal.Energy.alphaWindow p s.alpha0 := ⟨hq.2.2.1, hq.2.2.2.1⟩
    have htw : _root_.SFLean.Full.Thermal.Energy.temperatureWindow .logarithmic p s.alpha0 :=
      ⟨_root_.lt_of_lt_of_le (by norm_num) (hD03.trans hD), by change q.T.val ≤ _; rw [hden]; exact hq.2.2.2.2.1⟩
    obtain ⟨hT, hreg, hlower, hinc, hsmall⟩ :=
      hnum p .logarithmic hp haw (hDnum0.trans hD) htw
    have horb := _root_.SFLean.Full.W.CCAL.ShapeOrbitalStatement_holds hnormalize q hq.1
    have hk : _root_.SFLean.Full.Thermal.Energy.GlobalKineticStatement p := by
      intro sigma hsigma hkin
      simpa only [_root_.SFLean.Full.Thermal.Energy.globalCoefficient, p, _root_.SFLean.Full.Contrib.CCAL.energyParameters] using
        hglobal p (_root_.SFLean.Full.Contrib.CCAL.region q) _root_.rfl hp hreg.2.1 (_root_.SFLean.Full.Contrib.CCAL.region q) _root_.rfl sigma hsigma hkin
    have henergySmall := _root_.SFLean.Full.Contrib.ACAL.coefficient_small hp.2.2.1.le (_root_.le_max_left Ccut Clow) hsmall
    obtain ⟨d, hspec, _, hn, hg, heq', hv, hraw, hrawinc, hw⟩ :=
      _root_.SFLean.Full.W.CCAL.rawEnergyData_of_global hbasis hheat hstate heq hnonzero htrace
        p (hperm q hq.1) hk Cins Cf Ce Ccut hCf hcut hKe hframe
        ⟨hp, hreg.2.1, hCcut, henergySmall, horb⟩
    have he : _root_.SFLean.Full.Thermal.Energy.EnergyTargetStatement p (_root_.SFLean.Full.Thermal.Energy.lowerConstant p.geometry) (Cins+5/4) :=
      _root_.SFLean.Full.Thermal.Energy.energy_assembly p d (_root_.SFLean.Full.Thermal.Energy.lowerConstant p.geometry) Ce Cins Cf hp hreg.2.1 hn hg heq' hv
        (hent p hp.1) hraw hlower hrawinc hinc
    have hd := _root_.SFLean.Full.Fix2.THM1.certification_from_energy_v2 p d
      (_root_.SFLean.Full.Thermal.Energy.lowerConstant p.geometry) (Cins+5/4) he hspec hg heq'
    have hprob := _root_.SFLean.Full.W.ACAL.equilibrium_probability p d hd
    have ht := _root_.SFLean.Full.Contrib.ACAL.diagonalTilt_of_leaves hhalf hconstruct hspectrum htiltEnergy hsimple happrox
      hdpi p d hp hd hw
    have hradius : _root_.SFLean.Full.Thermal.Energy.radius p < 1/32 := by
      apply (_root_.div_lt_iff₀ hp.2.2.2.2).mpr
      have hD' := hDradius0.trans hD
      linarith [haw.2]
    obtain ⟨profile, hprof, hlowMom⟩ := hlow p d hp (by linarith [haw.1])
      (hDlow0.trans hD) (by linarith) hradius
      (_root_.SFLean.Full.Contrib.ACAL.coefficient_small hp.2.2.1.le (_root_.le_max_right Ccut Clow) hsmall) he hd ht
    have hA := (_root_.SFLean.Full.W.CCAL.InteriorGeometryStatement_holds q hq.1 A hAtest).1
    obtain ⟨_, Cphi, _, _, _, hprof⟩ := hprof
    have hlowTail := _root_.SFLean.Full.Fix2.THM1.lowTail_from_certified_bound_v2 p d
      A (profile A) s.ell alow Cphi (hprof A hA).1
      (hlowMom A hA) (hprof A hA).2
    obtain ⟨ho, hav, hsq⟩ := hpen' p .logarithmic hp haw (hDpen0.trans hD) htw
      d hspec he hg heq'
    have hlocal := _root_.SFLean.Full.Thermal.Spatial.penalty_assembly p d s.b a B E C ho hav hsq
    have hscale := _root_.SFLean.Full.Fix2.THM1.scale_pos_v2 p s.b hp hb
    have hcomparison' := hcomparison p s.b hp hscale
    have hgradient' := hgradient p s.b hp hscale hreg.2.2.2.2.2.2.2
    have htiltMean := hcloseTilt p d s.b a C Cgrad C0 Bmean hreg hd hprob ha hC hC0
      hCgrad hBmean hmean (habsorb p.alpha s.b hreg.2.1 hb hcompat.2.2.1)
      hlocal ht hcomparison' hgradient'
    have hmoment := _root_.SFLean.Full.W.ACAL.CloseMomentStatement_holds p d s.b Bmean
      A hp hprob hA.1 hscale (hgradient' A hA.1).1 htiltMean
    have hcloseSmall : (2*Bmean)*s.b^3 ≤ s.theta/C0 := by
      apply (_root_.le_div_iff₀ hC0).mpr
      simpa only [z, _root_.mul_assoc, _root_.mul_comm, _root_.mul_left_comm] using hcompat.2.2.2
    obtain ⟨L, hL⟩ := (hgradient' A hA.1).1.2.2.1
    have hcloseTail := _root_.SFLean.Full.Fix2.THM1.closeTail_from_moment_v2 p d A
      s.theta s.b Bmean C0 hp hb hC0 hcloseSmall hcomparison' hA.1 hL.continuous.measurable hmoment
    have hlowRate : c ≤ alow-2*s.ell := by
      have hell : s.ell ≤ alow/4 := hcompat.2.1
      linarith [_root_.min_le_left (alow/2) C0⁻¹]
    exact _root_.SFLean.Full.W.CCAL.tails_transport s q hq.1 d
      (hlaw _root_.SFLean.Full.W.CCAL.ConfigurationLawStatement_holds hjet hfk q hq.1 hp d hd) A c c
      (_root_.SFLean.Full.W.ACAL.lowTail_weaken p d s.ell c (alow-2*s.ell) A
        hp.2.2.2.2.le hlowRate hlowTail)
      (_root_.SFLean.Full.W.ACAL.closeTail_weaken p d s.theta s.b c C0⁻¹ A
        htheta.le hb.le hp.2.2.2.2.le (_root_.min_le_right _ _) hcloseTail)

end SFLean.Full.W.UFK
