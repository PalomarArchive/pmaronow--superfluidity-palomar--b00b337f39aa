module

public import SFLean.Full.Contrib.CC01.NormalCloseOperators
public import SFLean.Full.Fix2.OP.Response
public import SFLean.Full.Release.Winding.Package
public import SFLean.W.OPX004.HeatTraceBasis
public import SFLean.W.F2OP007.KernelIdentity
public import SFLean.W.F2OP010.TraceSupport
public import SFLean.W.NIX020.KernelAverage
public import SFLean.W.NIX001.Winding
public import SFLean.W.WRX032.Translation
public import SFLean.W.WRX030.TranslationContinuity
public import SFLean.W.WRX031.SmoothTranslation
public import SFLean.W.WRX033.WeakGraphTranslation
public import SFLean.W.WRX018.Multiplicity
public import SFLean.W.WRX012.GroupedSpectrum
public import SFLean.W.WRX013.SmoothTranslation
public import SFLean.W.WRX018.TranslationQuotient
public import SFLean.W.WRX014.ClosureTranslationDerivative
public import SFLean.W.WRX015.RestrictedMatrix
public import SFLean.W.WRX018.Hermitian
public import SFLean.W.WRX016.GeneratorCommute
public import SFLean.W.WRX017.Exponential
public import SFLean.W.WRX020.Reconstruction
public import SFLean.W.WRX019.Reconstruction
public import SFLean.W.WRX020.Energy
public import SFLean.W.WRX001.TotalMomentumSymmetry
public import SFLean.W.WRX005.TwistedExpansion
public import SFLean.W.WRX005.FiniteGraphLaws
public import SFLean.W.WRX004.FiniteBlockResolvent
public import SFLean.W.WRX002.GraphClosure
public import SFLean.W.WRX003.ResolventSelfAdjoint
public import SFLean.W.WRX005.Maximality
public import SFLean.W.WRX006.BlockGraphContainment
public import SFLean.W.WRX025.Diagonalization
public import SFLean.W.WRX026.BlockTrace
public import SFLean.W.WRX029.GroupedHeat
public import SFLean.W.WRX027.FiniteExponentialDerivative
public import SFLean.W.WRX029.Majorant
public import SFLean.W.WRX028.DominatedSeries
public import SFLean.W.WRX021.NamedTorusLaw
public import SFLean.W.WRX024.HalfKernel
public import SFLean.W.F2OP016.Solution
public import SFLean.W.WRX023.Pairing
public import SFLean.W.WRX024.CharacterTrace
public import SFLean.W.WRX007.PathMGF
public import SFLean.W.WRX011.PathSpectral
public import SFLean.W.WRX011.Momentum
public import SFLean.W.WRX008.FiniteTraceJets
public import SFLean.W.WRX009.OverlapSeriesJets
public import SFLean.W.WRX010.TwistedPartitionJets

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.Contrib.CC01
open SFLean.Full.Defs SFLean.Full.Operators

/-- Applied PATH factorization, with each antecedent supplied. -/
theorem normal_overlap : ∀ N L a β,
    SFLean.Full.Winding.Std N L a → SFLean.Full.Winding.OverlapFactorization N L a β :=
  SFLean.Full.W.PATH026.OverlapFactorizationStatement_holds
    SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    SFLean.Full.W.NIX001.euclidean_bridge_split
    SFLean.Full.W.PATH012.TorusKilledSplitStatement_holds
    SFLean.Full.W.PATH011.TorusKilledSymmetryStatement_holds
    SFLean.Full.W.PATH024.SymmetrizedKernelSplitStatement_holds
    SFLean.Full.W.PATH028.KernelTranslationStatement_holds
    SFLean.Full.W.PATH024.PartitionDiagonalStatement_holds

theorem normal_trace_identity (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2) :
    SFLean.Full.Fix2.OP.TorusBoseTraceIdentityStatementV2 :=
  SFLean.Full.Fix2.OP.torusBoseTraceIdentityFromV2
    SFLean.Full.W.F2OP010.torusKernelFinite
    SFLean.Full.W.F2OP007.TorusHeatKernelStatementV2_holds htrace
    SFLean.Full.W.F2OP010.torusLoopDisintegration

theorem normal_response_package (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2) :
    SFLean.Full.Response.WindingResponsePackageStatement :=
  SFLean.Full.Fix2.OP.responseFromLeavesV2 normal_closed_forms normal_operator
    normal_spectrum normal_heat
    (fun _ _ => SFLean.Full.W.OPX004.HeatTraceBasisStatement_holds)
    (fun _ _ => SFLean.Full.Fix2.OP.heatBasisIndependenceV2)
    (normal_trace_identity htrace) SFLean.Full.Release.Winding.thm_id_subgaussian normal_overlap
    SFLean.Full.W.WRX032.TorusTranslationLawStatement_holds
    SFLean.Full.W.WRX032.TranslationPullbackStatement_holds
    SFLean.Full.W.WRX030.TranslationContinuityStatement_holds
    SFLean.Full.W.WRX031.SmoothJetTranslationStatement_holds
    SFLean.Full.W.WRX032.JetClosureTranslationStatement_holds
    SFLean.Full.W.WRX033.WeakGraphTranslationStatement_holds
    SFLean.Full.W.WRX018.EnergyMultiplicityStatement_holds
    SFLean.Full.W.WRX012.GroupedSpectralEnumerationStatement_holds
    SFLean.Full.W.WRX013.SmoothTranslationDerivativeStatement_holds
    SFLean.Full.W.WRX018.SmoothTranslationQuotientStatement_holds
    SFLean.Full.W.WRX014.ClosureTranslationDerivativeStatement_holds
    SFLean.Full.W.WRX015.RestrictedTranslationMatrixStatement_holds
    SFLean.Full.W.WRX018.FiniteGeneratorHermitianStatement_holds
    SFLean.Full.W.WRX016.FiniteGeneratorCommuteStatement_holds
    SFLean.Full.W.WRX017.FiniteGeneratorExponentialStatement_holds
    SFLean.Full.W.WRX020.GeneratorBlockReconstructionStatement_holds
    SFLean.Full.W.WRX019.DerivativeBlockReconstructionStatement_holds
    SFLean.Full.W.WRX020.MomentumEnergyStatement_holds
    SFLean.Full.W.WRX001.TotalMomentumSymmetryStatement_holds
    SFLean.Full.W.WRX005.TwistedFormExpansionStatement_holds
    SFLean.Full.W.WRX005.FiniteBlockGraphLawsStatement_holds
    SFLean.Full.W.WRX004.FiniteBlockResolventStatement_holds
    (fun _ _ _ => SFLean.Full.W.WRX002.GraphClosureOperatorStatement_holds)
    (fun _ _ _ => SFLean.Full.W.WRX003.ResolventSelfAdjointStatement_holds)
    (fun N L a => SFLean.Full.W.WRX005.SelfAdjointGraphMaximalityStatement_holds
      (torusSpace N L a))
    SFLean.Full.W.WRX006.BlockGraphContainmentStatement_holds
    SFLean.Full.W.WRX025.FiniteSimultaneousDiagonalizationStatement_holds
    SFLean.Full.W.WRX026.BlockHeatTraceStatement_holds
    SFLean.Full.W.WRX029.GroupedWeightedHeatStatement_holds
    SFLean.Full.W.WRX027.FiniteExponentialDerivativeStatement_holds
    SFLean.Full.W.WRX029.HeatDerivativeMajorantStatement_holds
    SFLean.Full.W.WRX028.DominatedC2SeriesStatement_holds
    SFLean.Full.W.WRX021.NamedTorusLawAgreementStatement_holds
    SFLean.Full.W.WRX024.HalfKernelL2Statement_holds
    SFLean.Full.W.F2OP016.HeatKernelExpansionStatementV2_holds
    SFLean.Full.W.WRX023.KernelExpansionPairingStatement_holds
    SFLean.Full.W.WRX024.TranslationCharacterTraceStatement_holds
    SFLean.Full.W.WRX007.PathMGFDifferentiationStatement_holds
    SFLean.Full.W.WRX011.PathSpectralMGFEqualityStatement_holds
    SFLean.Full.W.WRX011.MomentumTraceSummabilityStatement_holds
    SFLean.Full.W.WRX008.FiniteTraceJetsStatement_holds
    SFLean.Full.W.WRX009.OverlapSeriesJetsStatement_holds
    SFLean.Full.W.WRX010.TwistedPartitionJetsStatement_holds

theorem normal_response_regularity_core
    (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2) :
    SFLean.Full.Challenge.V2.Normal.ResponseRegularityStatement := by
  intro N hN L a T ha hne
  simp only [SFLean.Full.Challenge.V2.Correspondence.NormalPaths.partition_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalPaths.bose_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalPaths.winding_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalPaths.variance_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalOperators.torusFreeEnergy_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalOperators.torusPartition_eq,
    SFLean.Full.Challenge.V2.Correspondence.NormalOperators.superfluidFraction_eq]
  obtain ⟨_, _, hc2, hlp, hder, hpc, hlo, hhi⟩ :=
    (normal_response_package htrace).2.2 N hN L a T ha hne
  have hr := (SFLean.Full.Release.Winding.thm_id_subgaussian N L a
    (SFLean.Full.Response.inverseTemperature T) ⟨hN, ha, hne⟩).1
  let := hr.2.2.1
  have hpc' : superfluidFraction N hN L a T =
      T.val * L.val ^ 2 / (2 * (N : ℝ)) * SFLean.Full.Response.windingVariance N L a T := by
    rw [hpc]
    field_simp [T.property.ne', (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne']
  exact ⟨pos_iff_ne_zero.mpr hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
    hr.2.2.2.2, hlp, hr.2.2.2.2.integrable (by norm_num), hc2,
    SFLean.Full.Fix2.OP.responsePhysicalMassIdentityFromV2 (normal_trace_identity htrace)
      N hN L a T ha hne, hder.deriv, hpc', hlo, hhi⟩

theorem normal_response_identity
    (htrace : SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2) :
    SFLean.Full.Normal.ResponseIdentityStatement := by
  intro N hN L a T ha hT hne
  let t : Temperature := ⟨T, hT⟩
  obtain ⟨_, _, hc2, hlp, _, hpc, _, _⟩ :=
    (normal_response_package htrace).2.2 N hN L a t ha hne
  have hd : SFLean.Full.Normal.durationOfReal T = t := by
    apply Subtype.ext
    simp [SFLean.Full.Normal.durationOfReal, hT, t]
  have hb : SFLean.Full.Normal.durationOfReal T⁻¹ =
      SFLean.Full.Response.inverseTemperature t := by
    apply Subtype.ext
    simp [SFLean.Full.Normal.durationOfReal, inv_pos.mpr hT, t,
      SFLean.Full.Response.inverseTemperature]
  have hpc' : superfluidFraction N hN L a t =
      T * L.val ^ 2 / (2 * (N : ℝ)) * SFLean.Full.Response.windingVariance N L a t := by
    rw [hpc]
    dsimp only [t]
    field_simp [hT.ne', (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne']
  refine ⟨?_, ?_, ?_⟩
  · unfold SFLean.Full.Normal.PhysicalMemLp
    rw [hb]
    exact hlp
  · simpa only [hd] using hc2.contDiffAt
  · unfold SFLean.Full.Normal.response
    rw [dite_eq_left hN, SFLean.Full.Normal.lengthOfReal_coe, hd]
    unfold SFLean.Full.Normal.PhysicalVariance
    rw [hb]
    exact hpc'

end SFLean.Full.Contrib.CC01
