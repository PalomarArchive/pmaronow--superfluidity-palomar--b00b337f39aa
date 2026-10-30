module

public import SFLean.W.CCAL.Energy
public import SFLean.W.CCAL.Dict
public import SFLean.W.CFIX.Permutation
public import SFLean.W.CFIX.Reuse
public import SFLean.W.ACAL.Transport
public import SFLean.W.F2TA006.Assembly
public import SFLean.W.THW049.Temperature

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.CFIX
open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CFIX
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Every remaining input is a spectral, localization, tilt, or literal-law lemma. -/
theorem spatialCalibration_of_leaves_v3
    (hweak : WeakBasisStatement)
    (hheat : CCAL.HeatComparisonStatement)
    (hstate : CCAL.GibbsStateStatement) (heq : CCAL.GibbsEqualityStatement)
    (hinsertion : CCAL.NormalizedInsertionStatement)
    (hframes : FourierFramesStatement) (hnonzero : CCAL.NonzeroSectorsStatement)
    (htrace : InsertionTraceStatement)
    (hkernel : ContainerKernelStatementV3) (hsymmetricTrace : SymmetricTraceStatement)
    (hdistinguishedTrace : DistinguishedTraceStatement)
    (hone : CCAL.OneParticleHeatStatement) (hgrand : IdealGrandStatement)
    (hentropy : EntropyFromGrandStatement) (hmarginals : CoordinateMarginalsStatement)
    (hssaCoordinate : CoordinateSSAStatement) (hent : MarginalEntropyStatement)
    (hcount : DenseCellCountStatement) (hgrid : GridCellEnergyStatement)
    (hsparse : SparseMassStatement) (hdense : DenseEnergyStatement)
    (hnormalize : BulkOrbitalNormalizationStatement)
    (hjet : ContainerJetDictionaryStatementV3)
    (hlabelled : LabelledContainerJetDictionaryStatementV3)
    (hprofiles : RemovalProfilesStatement)
    (horbitals : FillingOrbitalsStatement) (hfill : FillingVectorsStatement)
    (hmap : CCAL.FillingMapStatement)
    (hcolorSpectral : CCAL.ColorSpectralizationStatement)
    (hcolorDomain : ColorMarginalDomainsStatement) (hcolorEnergy : CCAL.ColorEnergyStatement)
    (hcolorEntropy : CCAL.ColorEntropyStatement)
    (hshort : ShortageLocalizationStatement)
    (hhalf : HalfKernelStatement) (hstates : TiltStatesStatement) (hdomains : TiltFiniteEnergyStatement)
    (hmultiplier : MultiplierDomainStatement)
    (hspectrum : CCAL.SquareRootSpectrumStatement) (htiltEnergy : CCAL.TiltEnergyStatement)
    (hsimple : CCAL.SimpleMixtureStatement)
    (happroxStates : CompanionSimpleStatesStatement) (happroxLower : CompanionLowerSemicontinuityStatement)
    (hposition : TiltPositionStatement)
    (hdiff : CCAL.ShortageDifferentialStatement)
    (hmasks : CCAL.ShellMasksStatement) (hlattice : CCAL.LatticeWeightsStatement)
    (hshell : CCAL.ShellPenaltyStatement) (haverage : ShellAverageStatement)
    (hsquare : SquareCompletionStatement) (hobs : CCAL.SpatialObservablesStatement)
    (hgradient : CCAL.CloseGradientStatement) (hcloseTilt : CloseTiltStatement)
    (hlaw : EquilibriumDictionaryStatementV3) :
    SUPC.SpatialCalibrationStatement := by
  intro hfk _ _
  have hssa := SUPC.entropySSA
  have hdpi := SUPC.mixtureDPI
  have hglobal := GlobalKineticStatement_holds
    (VolumeKineticVectorStatement_holds hsparse hdense hcount hgrid)
  have hbasis := SFLean.Full.W.ACAL.basis_of_leaves hweak
    SFLean.Full.W.ACAL.MinmaxIdentificationStatement_holds
  have hke := hentropy (hgrand hone)
  have htrace := htrace hweak
  have hperm := PositivePermutationStatementV3_holds
    hkernel hsymmetricTrace hdistinguishedTrace hlabelled hfk
  have hent := hent hke hmarginals (hssaCoordinate hssa)
  have hconstruct := SFLean.Full.W.ACAL.tiltConstruction_of_leaves hstates hdomains hke hmultiplier
  have happrox := SFLean.Full.W.ACAL.SimpleApproximationStatement_holds
    happroxStates happroxLower hposition hke
  have htiltEnergy := htiltEnergy (SFLean.Full.W.ACAL.WeakProductStatement_holds hmultiplier)
  have hdiff := hdiff hposition hhalf
  have hcloseTilt := hcloseTilt hposition hhalf
  have hobs := hobs hke hlattice
  have hshell := hshell hweak hmasks hke
  have haverage := haverage hlattice
  have hsquare := hsquare hlattice
  obtain ⟨Ccut, Cins, Cf, hCcut, hCins, hCf, hcut, _, hframe⟩ := hframes hinsertion
  obtain ⟨Ce, hCe, hKe⟩ := hke (1/2) (by norm_num)
  have hCinc : 0 < Cins+5/4 := by linarith
  have hcolor' := SFLean.Full.W.ACAL.TwoColorStatement_holds hke hcolorSpectral hcolorDomain
    hcolorEnergy hcolorEntropy hssa
  have hfill' := hfill horbitals ⟨Ccut/4, hcut⟩ SFLean.Full.W.THW039.RmsSymmetrizationStatement_holds
  obtain ⟨alowMin, alow, Clow, Dlow, hamin, halow, hClow, hDlow, hlow⟩ :=
    ACAL.lowMoments_of_leaves (hprofiles SFLean.Full.W.ACAL.CentralBumpStatement_holds) hfill'
      (SFLean.Full.W.ACAL.FillingSpectrumStatement_holds hmap) (hshort hweak) hcolor' hke hdiff
      (Cins+5/4) hCinc
  obtain ⟨apenMin, a, B, E, C, hapenMin, ha, hB, hE, hC, hpen⟩ :=
    SFLean.Full.W.F2TA006.penaltyNodeFamily_of_estimates (Cins+5/4)
      (hshell (Cins+5/4)) haverage hsquare hobs hcolor' hCinc
  obtain ⟨C0, hC0, hcomparison⟩ := SFLean.Full.W.ACAL.CloseComparisonStatement_holds
  obtain ⟨Cgrad, hCgrad, hgradient⟩ := hgradient
  obtain ⟨bmax, hbmax, hbmax1, habsorb⟩ := SFLean.Full.W.ACAL.absorption_radius a Cgrad ha hCgrad
  let Bmean := 2*C/a+1
  have hBmean : 0 < Bmean := by dsimp [Bmean]; positivity
  have hmean : 2*C/a ≤ Bmean := by dsimp [Bmean]; linarith
  let z : SUPT.SpatialBudget := ⟨max (2*alowMin) apenMin, alow/4, bmax, (2*Bmean)*C0⟩
  refine ⟨z, ⟨?_, by dsimp [z]; positivity, hbmax, by dsimp [z]; positivity⟩, ?_⟩
  · exact hapenMin.trans (le_max_right _ _)
  · intro s hs hcompat
    have ha0 : 2 ≤ s.alpha0 := hs.1.1
    have hb : 0 < s.b := hs.1.2.2.2.2.2.1
    have hb1 : s.b < 1 := hs.1.2.2.2.2.2.2.1
    have htheta : 0 < s.theta := hs.1.2.2.2.1
    have halphaLow : 2*alowMin ≤ s.alpha0 :=
      (le_max_left _ _).trans hcompat.1
    have halphaPen : apenMin ≤ s.alpha0 :=
      (le_max_right _ _).trans hcompat.1
    obtain ⟨_, _, _, _, _, _, _, _, Dpen, hDpen, hpen'⟩ :=
      hpen s.alpha0 halphaPen s.b hb hb1
    let Csmall := max Ccut Clow
    have hCsmall : 0 < Csmall := hCcut.trans_le (le_max_left _ _)
    obtain ⟨Dnum, hDnum, hnum⟩ := SFLean.Full.W.THW049.TemperatureThresholdStatement_holds
      s.alpha0 Ce Cf Csmall s.b ha0 hCe hCf hCsmall hb hb1
    let D0 := max 3 (max Dnum (max Dpen (max Dlow (64*s.alpha0+1))))
    have hD03 : 3 ≤ D0 := by simp [D0]
    have hDnum0 : Dnum ≤ D0 := by simp [D0, le_max_iff]
    have hDpen0 : Dpen ≤ D0 := by simp [D0, le_max_iff]
    have hDlow0 : Dlow ≤ D0 := by simp [D0, le_max_iff]
    have hDradius0 : 64*s.alpha0+1 ≤ D0 := by simp [D0, le_max_iff]
    let c := min (alow/2) C0⁻¹
    have hc : 0 < c := lt_min (by positivity) (inv_pos.mpr hC0)
    refine ⟨c, D0, hc, lt_of_lt_of_le (by norm_num) hD03, ?_⟩
    intro q hq A hAtest
    let p := energyParameters q
    have hp : parametersValid p := SFLean.Full.W.CCAL.energy_parameters_valid s hs D0 q hq
    have hden : density p = SUPC.density q := SFLean.Full.W.CCAL.energy_density q hq.1
    have hD : D0 ≤ density p := hden.symm ▸ hq.2.2.2.2.2.1
    have haw : alphaWindow p s.alpha0 := ⟨hq.2.2.1, hq.2.2.2.1⟩
    have htw : temperatureWindow .logarithmic p s.alpha0 :=
      ⟨lt_of_lt_of_le (by norm_num) (hD03.trans hD), by change q.T.val ≤ _; rw [hden]; exact hq.2.2.2.2.1⟩
    obtain ⟨hT, hreg, hlower, hinc, hsmall⟩ :=
      hnum p .logarithmic hp haw (hDnum0.trans hD) htw
    have horb := SFLean.Full.W.CCAL.ShapeOrbitalStatement_holds hnormalize q hq.1
    have hk : SFLean.Full.Thermal.Energy.GlobalKineticStatement p := by
      intro sigma hsigma hkin
      simpa only [globalCoefficient, p, energyParameters] using
        hglobal p (region q) rfl hp hreg.2.1 (region q) rfl sigma hsigma hkin
    have henergySmall := ACAL.coefficient_small hp.2.2.1.le (le_max_left Ccut Clow) hsmall
    obtain ⟨d, hspec, _, hn, hg, heq', hv, hraw, hrawinc, hw⟩ :=
      SFLean.Full.W.CCAL.rawEnergyData_of_global hbasis hheat hstate heq hnonzero htrace
        p (hperm q hq.1) hk Cins Cf Ce Ccut hCf hcut hKe hframe
        ⟨hp, hreg.2.1, hCcut, henergySmall, horb⟩
    have he : EnergyTargetStatement p (lowerConstant p.geometry) (Cins+5/4) :=
      energy_assembly p d (lowerConstant p.geometry) Ce Cins Cf hp hreg.2.1 hn hg heq' hv
        (hent p hp.1) hraw hlower hrawinc hinc
    have hd := SFLean.Full.Fix2.THM1.certification_from_energy_v2 p d
      (lowerConstant p.geometry) (Cins+5/4) he hspec hg heq'
    have hprob := SFLean.Full.W.ACAL.equilibrium_probability p d hd
    have ht := ACAL.diagonalTilt_of_leaves hhalf hconstruct hspectrum htiltEnergy hsimple happrox
      hdpi p d hp hd hw
    have hradius : radius p < 1/32 := by
      apply (div_lt_iff₀ hp.2.2.2.2).mpr
      have hD' := hDradius0.trans hD
      linarith [haw.2]
    obtain ⟨profile, hprof, hlowMom⟩ := hlow p d hp (by linarith [haw.1])
      (hDlow0.trans hD) (by linarith) hradius
      (ACAL.coefficient_small hp.2.2.1.le (le_max_right Ccut Clow) hsmall) he hd ht
    have hA := (SFLean.Full.W.CCAL.InteriorGeometryStatement_holds q hq.1 A hAtest).1
    obtain ⟨_, Cphi, _, _, _, hprof⟩ := hprof
    have hlowTail := SFLean.Full.Fix2.THM1.lowTail_from_certified_bound_v2 p d
      A (profile A) s.ell alow Cphi (hprof A hA).1
      (hlowMom A hA) (hprof A hA).2
    obtain ⟨ho, hav, hsq⟩ := hpen' p .logarithmic hp haw (hDpen0.trans hD) htw
      d hspec he hg heq'
    have hlocal := penalty_assembly p d s.b a B E C ho hav hsq
    have hscale := SFLean.Full.Fix2.THM1.scale_pos_v2 p s.b hp hb
    have hcomparison' := hcomparison p s.b hp hscale
    have hgradient' := hgradient p s.b hp hscale hreg.2.2.2.2.2.2.2
    have htiltMean := hcloseTilt p d s.b a C Cgrad C0 Bmean hreg hd hprob ha hC hC0
      hCgrad hBmean hmean (habsorb p.alpha s.b hreg.2.1 hb hcompat.2.2.1)
      hlocal ht hcomparison' hgradient'
    have hmoment := SFLean.Full.W.ACAL.CloseMomentStatement_holds p d s.b Bmean
      A hp hprob hA.1 hscale (hgradient' A hA.1).1 htiltMean
    have hcloseSmall : (2*Bmean)*s.b^3 ≤ s.theta/C0 := by
      apply (le_div_iff₀ hC0).mpr
      simpa only [z, mul_assoc, mul_comm, mul_left_comm] using hcompat.2.2.2
    obtain ⟨L, hL⟩ := (hgradient' A hA.1).1.2.2.1
    have hcloseTail := SFLean.Full.Fix2.THM1.closeTail_from_moment_v2 p d A
      s.theta s.b Bmean C0 hp hb hC0 hcloseSmall hcomparison' hA.1 hL.continuous.measurable hmoment
    have hlowRate : c ≤ alow-2*s.ell := by
      have hell : s.ell ≤ alow/4 := hcompat.2.1
      linarith [min_le_left (alow/2) C0⁻¹]
    exact SFLean.Full.W.CCAL.tails_transport s q hq.1 d
      (hlaw SFLean.Full.W.CCAL.ConfigurationLawStatement_holds hjet hfk q hq.1 hp d hd) A c c
      (SFLean.Full.W.ACAL.lowTail_weaken p d s.ell c (alow-2*s.ell) A
        hp.2.2.2.2.le hlowRate hlowTail)
      (SFLean.Full.W.ACAL.closeTail_weaken p d s.theta s.b c C0⁻¹ A
        htheta.le hb.le hp.2.2.2.2.le (min_le_right _ _) hcloseTail)

end SFLean.Full.W.CFIX
