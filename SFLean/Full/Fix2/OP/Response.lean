module

public import SFLean.Full.Fix2.OP.RankOne
public import SFLean.Full.Fix2.OP.Paths
public import SFLean.Full.Response.Solution

@[expose] public section

/-! The dependent concrete law and Hermitian basis task at the response boundary. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Operators SFLean.Full.Defs SFLean.Full.Response
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.OP

theorem responseBoseTraceFromV2 (hFK : TorusBoseTraceIdentityStatementV2) :
    TorusBoseTraceIdentityStatement physicalRawLaw physicalBoseKernel := by
  refine ⟨hFK.2.1, ?_⟩
  intro N hN L a T ha hne
  rw [hFK.2.2 N hN L a T ha hne]
  have hm : Measurable (fun s : Paths.Sample N L => (⟨N, L, s⟩ : PathCarrier)) :=
    (sigmaMkMeasurable N).comp (sigmaMkMeasurable L)
  simp only [physicalRawLaw, Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  rfl

theorem responsePhysicalMassIdentityFromV2 (hFK : TorusBoseTraceIdentityStatementV2)
    (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ) (T : Temperature)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) :
    torusPartition N L a T 0 = Paths.partition N L a (inverseTemperature T) :=
  hFK.2.2 N hN L a T ha hne

def HeatKernelExpansionStatementV2 : Prop :=
  TorusBoseTraceIdentityStatementV2 → TorusMinmaxSpectrumStatement → TorusHeatTraceStatement →
  (∀ N L, HeatBasisIndependenceStatementV2 (H := TorusL2 N L) (ι := Direction N)) →
  ∀ N, 0 < N → ∀ L a β, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ (B : EnergyBlocks N L a), SpectralBlocks B → HalfKernelL2 N L a β →
      HalfKernelExpansion B β

theorem overlapTracePackageFromV2
    (hFK : TorusBoseTraceIdentityStatementV2)
    (hspec : TorusMinmaxSpectrumStatement) (hheat : TorusHeatTraceStatement)
    (hbasis : ∀ N L, HeatBasisIndependenceStatementV2 (H := TorusL2 N L) (ι := Direction N))
    (hlaw : NamedTorusLawAgreementStatement) (hwind : Winding.ThmIdSubgaussianStatement)
    (hhalf : ∀ N L a β, Winding.Std N L a → Winding.OverlapFactorization N L a β)
    (hL2 : HalfKernelL2Statement) (hexpand : HeatKernelExpansionStatementV2)
    (hpair : KernelExpansionPairingStatement) (hchar : TranslationCharacterTraceStatement) :
    OverlapTracePackageStatement := by
  intro N hN L a β ha hne U B hU hB hT
  have hk := hL2 hlaw hwind hhalf N hN L a β ha hne
  have he := hexpand hFK hspec hheat hbasis N hN L a β ha hne B hB hk
  exact hchar N L a U B β hB hT (hpair hlaw hhalf N hN L a β ha hne U B hU hB hk he)

theorem responseDerivativePackageFromV2
    (hFK : TorusBoseTraceIdentityStatementV2)
    (hwind : Winding.ThmIdSubgaussianStatement) (hheat : TorusHeatTraceStatement)
    (hweighted : GroupedWeightedHeatStatement) (hoverlap : OverlapTracePackageStatement)
    (hpath : PathMGFDifferentiationStatement) (hequality : PathSpectralMGFEqualityStatement)
    (hmoments : MomentumTraceSummabilityStatement) (hsquare : FiniteMomentumSquarePositiveStatement)
    (hfinite : FiniteTraceJetsStatement) (hoverlapJets : OverlapSeriesJetsStatement)
    (htwistJets : TwistedPartitionJetsStatement) (hcompare : MGFJetComparisonStatement) :
    ResponseDerivativePackageStatement :=
  responseDerivativePackage (responseBoseTraceFromV2 hFK) hwind hheat hweighted hoverlap
    hpath hequality hmoments hsquare hfinite hoverlapJets htwistJets hcompare

theorem responseFromLeavesV2
    (hclosed : TorusClosedFormsStatement) (hop : TorusOperatorStatement)
    (hspec : TorusMinmaxSpectrumStatement) (hheat : TorusHeatTraceStatement)
    (htrace : ∀ N L, HeatTraceBasisStatement (H := TorusL2 N L) (ι := Direction N))
    (hbasis : ∀ N L, HeatBasisIndependenceStatementV2 (H := TorusL2 N L) (ι := Direction N))
    (hFK : TorusBoseTraceIdentityStatementV2)
    (hwind : Winding.ThmIdSubgaussianStatement)
    (hhalf : ∀ N L a β, Winding.Std N L a → Winding.OverlapFactorization N L a β)
    (hlaw : TorusTranslationLawStatement) (hpull : TranslationPullbackStatement)
    (hcont : TranslationContinuityStatement) (hsmooth : SmoothJetTranslationStatement)
    (hjet : JetClosureTranslationStatement) (hgraph : WeakGraphTranslationStatement)
    (hmult : EnergyMultiplicityStatement) (henum : GroupedSpectralEnumerationStatement)
    (hsobSmooth : SmoothTranslationDerivativeStatement)
    (hsobBound : SmoothTranslationQuotientStatement) (hsobClosure : ClosureTranslationDerivativeStatement)
    (hrep : RestrictedTranslationMatrixStatement)
    (hherm : FiniteGeneratorHermitianStatement) (hcomm : FiniteGeneratorCommuteStatement)
    (hexp : FiniteGeneratorExponentialStatement) (hrecon : GeneratorBlockReconstructionStatement)
    (hdiff : DerivativeBlockReconstructionStatement) (henergy : MomentumEnergyStatement)
    (hsym : TotalMomentumSymmetryStatement) (hexpand : TwistedFormExpansionStatement)
    (hgraphLaws : FiniteBlockGraphLawsStatement) (hres : FiniteBlockResolventStatement)
    (hclosure : ∀ N L a, GraphClosureOperatorStatement (torusSpace N L a))
    (hsa : ∀ N L a, ResolventSelfAdjointStatement (torusSpace N L a))
    (hmax : ∀ N L a, SelfAdjointGraphMaximalityStatement (torusSpace N L a))
    (hcontain : BlockGraphContainmentStatement)
    (hdiag : FiniteSimultaneousDiagonalizationStatement) (hblockHeat : BlockHeatTraceStatement)
    (hweight : GroupedWeightedHeatStatement) (hfiniteDiff : FiniteExponentialDerivativeStatement)
    (hmajor : HeatDerivativeMajorantStatement) (hsum : DominatedC2SeriesStatement)
    (hlawAgreement : NamedTorusLawAgreementStatement) (hL2 : HalfKernelL2Statement)
    (hkernelExpand : HeatKernelExpansionStatementV2) (hpair : KernelExpansionPairingStatement)
    (hchar : TranslationCharacterTraceStatement) (hpathDiff : PathMGFDifferentiationStatement)
    (hmgf : PathSpectralMGFEqualityStatement) (hmomentSum : MomentumTraceSummabilityStatement)
    (hfiniteJets : FiniteTraceJetsStatement) (hoverlapJets : OverlapSeriesJetsStatement)
    (htwistJets : TwistedPartitionJetsStatement) :
    WindingResponsePackageStatement := by
  have hT := translationPackage hlaw hpull hcont hsmooth hjet hgraph hclosed
  have hS := sobolevTranslationDerivative hsobSmooth hsobBound hsobClosure
  have hM := momentumPackage hspec hheat hmult henum hS hrep restrictedGeneratorDerivative
    hherm hcomm hexp hrecon hdiff henergy
  have hC := blockCorePackage hop hsym hexpand hgraphLaws hres hclosure hsa hmax
    relationClosureLaws hcontain
  have hTr := tracePackage hspec hheat htrace hdiag hblockHeat hweight hfiniteDiff hmajor hsum
  have hO := overlapTracePackageFromV2 hFK hspec hheat hbasis hlawAgreement hwind hhalf hL2
    hkernelExpand hpair hchar
  have hD := responseDerivativePackageFromV2 hFK hwind hheat hweight hO hpathDiff hmgf
    hmomentSum finiteMomentumSquarePositive hfiniteJets hoverlapJets htwistJets mgfJetComparison
  exact responsePackage hT hM hC hTr hD


end SFLean.Full.Fix2.OP
