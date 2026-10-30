module

public import SFLean.Full.Response.Assembly
public import SFLean.Full.Response.JetComparison

@[expose] public section

/-! Direct assembly from the open leaves, with the OP and PATH interfaces unchanged. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

theorem responseFromLeaves
    (hclosed : TorusClosedFormsStatement) (hop : TorusOperatorStatement)
    (hspec : TorusMinmaxSpectrumStatement) (hheat : TorusHeatTraceStatement)
    (htrace : ∀ N L, HeatTraceBasisStatement (H := TorusL2 N L) (ι := Direction N))
    (hbasis : ∀ N L, HeatBasisIndependenceStatement (H := TorusL2 N L) (ι := Direction N))
    (hFK : TorusBoseTraceIdentityStatement physicalRawLaw physicalBoseKernel)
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
    (hkernelExpand : HeatKernelExpansionStatement) (hpair : KernelExpansionPairingStatement)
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
  have hO := overlapTracePackage hFK hspec hheat hbasis hlawAgreement hwind hhalf hL2
    hkernelExpand hpair hchar
  have hD := responseDerivativePackage hFK hwind hheat hweight hO hpathDiff hmgf
    hmomentSum finiteMomentumSquarePositive hfiniteJets hoverlapJets htwistJets mgfJetComparison
  exact responsePackage hT hM hC hTr hD

end SFLean.Full.Response
