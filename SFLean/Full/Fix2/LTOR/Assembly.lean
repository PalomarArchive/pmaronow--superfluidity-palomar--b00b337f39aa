module

public import SFLean.Full.Fix2.LTOR.Targets
public import SFLean.Full.Fix2.LTOR.SurgeryBridge
public import SFLean.Full.Fix2.LTOR.ScaledAssembly
public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import SFLean.Full.Fix2.LTOR.Parameters
public import SFLean.Full.Fix2.LTOR.MassNodes
public import SFLean.Full.Fix2.LTOR.LimitAssembly
public import SFLean.Full.Torus.Assembly
public import SFLean.Full.Fix2.LTOR.Spatial
public import SFLean.Full.Fix2.LTOR.SystemAssembly

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def ArchitectureStatementV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  SpatialLocalConditionsV2 sc → HeadlineStatementV2 sc ∧ SlabLawStatement ∧ MassBoundsStatementV2 ∧ SlabInsertionStatement ∧
    SlabSystemStatementV2 ∧ ScaledTheoremStatementV2

theorem assemble_from_nodes_v2 (sc : SFLean.Skeleton.Spatial)
    (hprojection : BridgeProjectionStatement) (hsplit : EuclideanBridgeSplitStatement)
    (hbridgeKernel : EuclideanKernelMeasurableStatement)
    (hroutes : SFLean.Full.Routes.H5PackageStatement)
    (hsurgery : ∀ S, SFLean.SkeletonB.ThmSurgeryStatementV2 S)
    (hpc : PollockCeperleyStatement)
    (hheatTrace : SFLean.Full.Operators.TorusHeatTraceStatement)
    (hwinding : SFLean.Full.Winding.ThmIdSubgaussianStatement)
    (hupper : SFLean.Full.Winding.UniversalScalingUpperStatement)
    (hhalfBorel : HalfEventsBorelStatement) (heligBorel : EligibilityBorelStatement)
    (hallocBorel : AllocationBorelStatement) (hexposeBorel : ExposureBorelStatement)
    (hprob : SlabProbabilityStatement) (hretained : RetainedEligibilityInvariantStatement)
    (hfrozen : FrozenEligibilityInvariantStatement) (hweights : AllocationWeightInvariantStatement)
    (hencoding : FiberEncodingStatement) (hextend : PermutationExtensionStatement)
    (hfactor : DensityFactorizationStatement) (hmatchingBorel : MatchingKernelBorelStatement)
    (hfinite : FiniteNormalizerStatement) (hpositive : PositiveNormalizerStatement)
    (hconditional : ConditionalKernelStatement) (hdisintegration : ConditionalDisintegrationStatement)
    (htables : TableValidityStatement) (hhalfDepend : HalfDependenceStatement)
    (hregularHalf : RegularToHalfStatement) (hchart : LocalChartStatement)
    (hrange : RangeStatement) (hdistant : DistantAvoidanceStatement)
    (hsurvive : SurvivalFactorizationBridgeStatement) (hrows : NearbyRowsStatement)
    (hhalfMeas : HalfProbabilitiesBorelStatementV2) (hhalfRange : HalfProbabilitiesRangeStatementV2)
    (hintersect : CrossSuccessIntersectionStatementV2) (hcrossLower : CrossedMidpointLowerStatementV2)
    (hmidpoint : MidpointFactorizationStatementV2) (hmassUpper : UniversalMassUpperStatement)
    (hchecks : PairChecksBorelStatement) (hendpoint : EndpointWindowsStatement)
    (hresidual : ResidualThirdMomentStatement) (hinterval : IntervalCollisionStatement)
    (hmeshTail : MeshTailStatement) (hfirstHalf : FirstHalfCollisionStatement)
    (hreversal : BridgeReversalStatement) (hcollision : CollisionReversalAssemblyStatement)
    (hnormalize : CollisionNormalizationStatement) (hunion : InsertionUnionStatement)
    (hsource : SourceEligibleCountStatement) (htrial : TrialBorelStatementV2)
    (hcutoff : FreeTrialCutoffStatementV2 sc) (hobstacle : AveragedObstacleStatementV2 sc)
    (hsmallTime : SmallTimeFailureStatementV2 sc) (husefulMarkov : UsefulMarkovStatementV2)
    (hhyperLaplace : HypergeometricLaplaceStatement) (hhyperChernoff : HypergeometricChernoffStatement)
    (hblock : BlockUniformStatement) (husefulAccess : UsefulAccessibleStatementV2)
    (hshortage : ConditionalShortageStatementV2) (hdominate : VulnerableDominationStatementV2)
    (hcellProduct : ConditionalCellProductStatementV2) (hexpand : CorrelatedCertificateExpansionStatementV2)
    (hrouteSelect : RouteSelectionStatement)
    (hscaleThreshold : LocalScaleThresholdStatement) (hdensity : DensitySelectionStatement)
    (hadapter : AdapterConstructionStatementV2) (hmatchModel : MatchingModelBridgeStatementV2)
    (hanalyticModel : AnalyticModelBridgeStatementV2) (hrareModel : RareModelBridgeStatementV2)
    (hrouteModel : RouteModelBridgeStatementV2) (hnumericModel : SurgeryNumericsBridgeStatementV2)
    (hconstruct : CanonicalConstructionBridgeStatement) (hmarkov : KernelMarkovBridgeStatementV2)
    (htransport : KernelTransportBridgeStatementV2) (hchi : ChiComparisonBridgeStatementV2)
    (hlocalDisplacement : LocalEndpointDisplacementStatement) (hcycleReduce : WindingCycleReductionStatement)
    (hgain : WindingGainBridgeStatementV2) (hvulnerableParams : VulnerableParameterBridgeStatementV2)
    (hamplify : OneSlabAmplificationAdapterStatement) (hnonempty : ScaledNonemptyStatement)
    (hcfgDilate : ConfigurationDilationStatement) (hL2Dilate : L2DilationStatement)
    (hsmooth : SmoothDilationStatement) (hclosure : ClosureDilationStatement)
    (hform : TwistedFormDilationStatement) (hminmax : MinmaxDilationStatement)
    (hheat : HeatDilationStatement) (hcurvature : CurvatureDilationStatement)
    (hnormalizedVariance : NormalizedVarianceBridgeStatement) (hweak : WeakVarianceTransferStatement) :
    ArchitectureStatementV2 sc := by
  intro hsc
  have hsurvival := hsurvive hrange hdistant half_range hchart
  have hlaw := assemble_slab_law hhalfBorel heligBorel hallocBorel hexposeBorel hprob
    hretained hfrozen hweights hencoding hextend hsurvival hfactor hmatchingBorel
    hpositive hfinite hconditional hdisintegration
  have hmass := assemble_mass_bounds_v2 hsplit hbridgeKernel hhalfBorel hhalfDepend hchart
    hhalfRange hhalfMeas hintersect hcrossLower hmidpoint hmassUpper
  have hins := assemble_insertion hprojection hsplit hresidual hchart hendpoint hmeshTail
    hinterval hfirstHalf hreversal hhalfBorel hcollision hnormalize hchecks hrows hunion
  have huse := assemble_usefulness_v2 sc hcutoff hobstacle htrial hsource hregularHalf hsmallTime husefulMarkov
  have hv := assemble_vulnerable_v2 hblock hhyperLaplace hhyperChernoff hshortage hcellProduct
    husefulAccess hregularHalf hdominate hprob hexpand
  have hparams := assemble_parameters_v2 sc hroutes hrouteSelect huse hins certificate_monotonicity
    (thermal_selection_v2 sc) hscaleThreshold hdensity
  have hsystem := assemble_slab_system_v2 htables hrows hmass hv hvulnerableParams
  have hcycle := hcycleReduce hlocalDisplacement hchart htables
  have hmoves := assemble_move_supply_v2 hadapter hlaw hprob htables hchecks hmass hins hrows hv
    hvulnerableParams hroutes hmatchModel hanalyticModel hrareModel hrouteModel hnumericModel
    hconstruct hsurgery hmarkov htransport hchi hcycle hgain
  have hscaled := assemble_scaled_v2 hmoves hamplify hnonempty hpc
  have hfreeEnergy := assemble_free_energy_dilation hheatTrace hL2Dilate hsmooth hclosure hform hminmax hheat
  have hdilate := assemble_dilation hpc hcfgDilate hfreeEnergy hcurvature
  exact ⟨assemble_headlines_v2 sc hparams hscaled hnonempty hdilate hpc
    (hnormalizedVariance hpc hwinding) (hweak hupper hwinding),hlaw,hmass,hins,hsystem,hscaled⟩

/-- The authorized thermal input selects one witness for every downstream clause. -/
def SharedArchitectureStatementV2 : Prop :=
  SharedSpatialSupplyStatementV2 →
    ∃ sc : SFLean.Skeleton.Spatial, SpatialLocalConditionsV2 sc ∧ HeadlineConclusionV2 sc ∧
      SlabLawStatement ∧ MassBoundsStatementV2 ∧ SlabInsertionStatement ∧
      SlabSystemStatementV2 ∧ ScaledTheoremStatementV2

theorem assemble_shared_architecture_v2
    (harchitecture : ∀ sc, TorusSupplyStatementV2 sc → ArchitectureStatementV2 sc) :
    SharedArchitectureStatementV2 := by
  rintro ⟨sc,hsupply⟩
  have h := harchitecture sc hsupply hsupply.1
  exact ⟨sc,hsupply.1,h.1 hsupply.1 hsupply,h.2⟩

end SFLean.Full.Fix2.LTOR
