module

public import SFLean.Full.Response.Easy

@[expose] public section

/-! The two manuscript targets follow from the stated leaves and the upstream packages. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

theorem lemIdBlocks (htranslation : TranslationPackageStatement)
    (hmomentum : MomentumPackageStatement) (hcore : BlockCorePackageStatement)
    (htrace : TracePackageStatement) : LemIdBlocksStatement := by
  intro N hN L a T ha hne
  obtain ⟨U, hU, hform, hcomm⟩ := htranslation N L a
  obtain ⟨B, hB, hH, hT, hD, hE⟩ := hmomentum N hN L a ha hne U hU hcomm
  obtain ⟨hA, hC⟩ := hcore N L a ha B hB hH hD
  obtain ⟨hZ, hS, hF⟩ := htrace N hN L a T ha hne B hB hH hE hC
  exact ⟨U, B, hU, hform, hcomm, hB, hH, hT, hD, hE, hA, hC, hZ, hS, hF⟩

def ResponseDerivativePackageStatement : Prop :=
  ∀ N (hN : 0 < N), ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ U (B : EnergyBlocks N L a), LemIdBlocksConclusion U B T → PropIdWindingConclusion B hN T

theorem responseDerivativePackage
    (hFK : TorusBoseTraceIdentityStatement physicalRawLaw physicalBoseKernel)
    (hwind : Winding.ThmIdSubgaussianStatement) (hheat : TorusHeatTraceStatement)
    (hweighted : GroupedWeightedHeatStatement) (hoverlap : OverlapTracePackageStatement)
    (hpath : PathMGFDifferentiationStatement) (hequality : PathSpectralMGFEqualityStatement)
    (hmoments : MomentumTraceSummabilityStatement) (hsquare : FiniteMomentumSquarePositiveStatement)
    (hfinite : FiniteTraceJetsStatement) (hoverlapJets : OverlapSeriesJetsStatement)
    (htwistJets : TwistedPartitionJetsStatement) (hcompare : MGFJetComparisonStatement) :
    ResponseDerivativePackageStatement := by
  intro N hN L a T ha hne U B hb
  obtain ⟨hU, _, _, hB, hH, hTr, _, hE, _, _, hZ, hSeries, hVec⟩ := hb
  have hpositive : 0 < (torusPartition N L a T 0).toReal :=
    ENNReal.toReal_pos (hZ 0).1 (hZ 0).2.1
  have hp := hpath hwind N hN L a T ha hne
  have hm := hmoments hweighted hheat N hN L a T ha hne B hB hH hE
  have ho := hoverlap N hN L a (inverseTemperature T) ha hne U B hU hB hTr
  have he := hequality hwind hFK N hN L a T ha hne B hp ho
  have hj := hoverlapJets hfinite hweighted hheat N hN L a T ha hne B hB hH hE
    (hZ 0).2.2 hm
  obtain ⟨hfirst, hsecond⟩ := hcompare N L a T B hpositive hp hj he
  obtain ⟨hmean, hmomentMean⟩ := realImaginaryMeans T L _ _ hfirst
  have hv := variance_from_square N L a T hp.1 hp.2.1 hmean _ hsecond
  have hnonneg := momentumMoment_nonneg hsquare B T hH hpositive
  have ht := htwistJets hfinite N L a T B hB hH hSeries (fun ϑ => (hZ ϑ).2.2) hm
  let Z := fun s => (torusPartition N L a T (axialTwist s)).toReal
  have hpos : ∀ s, 0 < Z s := fun s =>
    ENNReal.toReal_pos (hZ (axialTwist s)).1 (hZ (axialTwist s)).2.1
  have hzero : HasDerivAt Z 0 0 := by simpa only [hmomentMean, mul_zero] using ht.2.1
  have hlog := freeEnergyCurvature T Z _ hpos ht.1 hzero ht.2.2
  have heqF : torusFreeEnergy N L a T = (fun s => -T.val * Real.log (Z s)) := by
    funext s
    have hg : torusPartition N L a T (axialTwist s) ≠ 0 ∧
        torusPartition N L a T (axialTwist s) ≠ ⊤ :=
      ⟨(hZ (axialTwist s)).1, (hZ (axialTwist s)).2.1⟩
    simp only [torusFreeEnergy, torusFreeEnergyVector, freeEnergy, Z,
      ite_eq_left hg]
  rw [← heqF] at hlog
  have haxial : axialTwist 0 = 0 := by ext c; simp [axialTwist]
  have hcurv : HasDerivAt (deriv (torusFreeEnergy N L a T))
      (T.val * windingVariance N L a T) 0 := by
    apply hlog.congr_deriv
    change -T.val * ((-2 * T.val⁻¹ * N / L.val ^ 2 +
      4 * (T.val⁻¹) ^ 2 / L.val ^ 2 * momentumMoment B T 2) *
      (torusPartition N L a T 0).toReal) /
      (torusPartition N L a T (axialTwist 0)).toReal = _
    rw [haxial, hv]
    field_simp [hpositive.ne']
    ring
  obtain ⟨hpc, hmoment, hlo, hhi⟩ := responseAlgebra N hN L a T _ hnonneg hv hcurv
  exact ⟨hp.1, hp.2.1, hm, hmean, hmomentMean, hnonneg, hv,
    scalarFreeEnergyC2 N L a T hVec, hcurv, hpc, hmoment, hlo, hhi⟩

theorem propIdWinding (hblocks : LemIdBlocksStatement)
    (hderivatives : ResponseDerivativePackageStatement) : PropIdWindingStatement := by
  intro N hN L a T ha hne
  obtain ⟨U, B, hB⟩ := hblocks N hN L a T ha hne
  exact ⟨U, B, hB, hderivatives N hN L a T ha hne U B hB⟩

theorem pollockCeperley (hresponse : PropIdWindingStatement) : PollockCeperleyStatement := by
  intro N hN L a T ha hne
  obtain ⟨U, B, hb, hp⟩ := hresponse N hN L a T ha hne
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hZ, _, hVec⟩ := hb
  obtain ⟨_, hLp, _, _, _, _, _, hscalar, hcurv, hpc, _, hlo, hhi⟩ := hp
  exact ⟨fun ϑ => ⟨(hZ ϑ).1, (hZ ϑ).2.1⟩, hVec, hscalar, hLp, hcurv, hpc, hlo, hhi⟩

theorem responsePackage (htranslation : TranslationPackageStatement)
    (hmomentum : MomentumPackageStatement) (hcore : BlockCorePackageStatement)
    (htrace : TracePackageStatement) (hderivatives : ResponseDerivativePackageStatement) :
    LemIdBlocksStatement ∧ PropIdWindingStatement ∧ PollockCeperleyStatement := by
  have hb := lemIdBlocks htranslation hmomentum hcore htrace
  have hp := propIdWinding hb hderivatives
  exact ⟨hb, hp, pollockCeperley hp⟩

end SFLean.Full.Response
