module

public import SFLean.Full.Torus.DilationNodes
public import SFLean.Full.Torus.SystemAssembly

@[expose] public section

/-! Conditional torus assembly from the named proof nodes. -/
noncomputable section
open MeasureTheory
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def ArchitectureStatement (sc : SFLean.Skeleton.Spatial) : Prop :=
  HeadlineStatement sc ∧ SlabLawStatement ∧ MassBoundsStatement ∧ SlabInsertionStatement ∧
    SlabSystemStatement ∧ ScaledTheoremStatement

theorem assemble_from_nodes (sc : SFLean.Skeleton.Spatial) (hsc : sc.Basic)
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
    (hhalfMeas : HalfProbabilitiesBorelStatement) (hhalfRange : HalfProbabilitiesRangeStatement)
    (hintersect : CrossSuccessIntersectionStatement) (hcrossLower : CrossedMidpointLowerStatement)
    (hmidpoint : MidpointFactorizationStatement) (hmassUpper : UniversalMassUpperStatement)
    (hchecks : PairChecksBorelStatement) (hendpoint : EndpointWindowsStatement)
    (hresidual : ResidualThirdMomentStatement) (hinterval : IntervalCollisionStatement)
    (hmeshTail : MeshTailStatement) (hfirstHalf : FirstHalfCollisionStatement)
    (hreversal : BridgeReversalStatement) (hcollision : CollisionReversalAssemblyStatement)
    (hnormalize : CollisionNormalizationStatement) (hunion : InsertionUnionStatement)
    (hsource : SourceEligibleCountStatement) (htrial : TrialBorelStatement)
    (hcutoff : FreeTrialCutoffStatement sc) (hobstacle : AveragedObstacleStatement sc)
    (hsmallTime : SmallTimeFailureStatement sc) (husefulMarkov : UsefulMarkovStatement)
    (hhyperLaplace : HypergeometricLaplaceStatement) (hhyperChernoff : HypergeometricChernoffStatement)
    (hblock : BlockUniformStatement) (husefulAccess : UsefulAccessibleStatement)
    (hshortage : ConditionalShortageStatement) (hdominate : VulnerableDominationStatement)
    (hcellProduct : ConditionalCellProductStatement) (hexpand : CorrelatedCertificateExpansionStatement)
    (hrouteSelect : RouteSelectionStatement) (hthermalSelect : ThermalSelectionStatement sc)
    (hscaleThreshold : LocalScaleThresholdStatement) (hdensity : DensitySelectionStatement)
    (hadapter : AdapterConstructionStatement) (hmatchModel : MatchingModelBridgeStatement)
    (hanalyticModel : AnalyticModelBridgeStatement) (hrareModel : RareModelBridgeStatement)
    (hrouteModel : RouteModelBridgeStatement) (hnumericModel : SurgeryNumericsBridgeStatement)
    (hconstruct : CanonicalConstructionBridgeStatement) (hmarkov : KernelMarkovBridgeStatement)
    (htransport : KernelTransportBridgeStatement) (hchi : ChiComparisonBridgeStatement)
    (hlocalDisplacement : LocalEndpointDisplacementStatement) (hcycleReduce : WindingCycleReductionStatement)
    (hgain : WindingGainBridgeStatement) (hvulnerableParams : VulnerableParameterBridgeStatement)
    (hamplify : OneSlabAmplificationAdapterStatement) (hnonempty : ScaledNonemptyStatement)
    (hcfgDilate : ConfigurationDilationStatement) (hL2Dilate : L2DilationStatement)
    (hsmooth : SmoothDilationStatement) (hclosure : ClosureDilationStatement)
    (hform : TwistedFormDilationStatement) (hminmax : MinmaxDilationStatement)
    (hheat : HeatDilationStatement) (hcurvature : CurvatureDilationStatement)
    (hnormalizedVariance : NormalizedVarianceBridgeStatement) (hweak : WeakVarianceTransferStatement) :
    ArchitectureStatement sc := by
  have hsurvival := hsurvive hrange hdistant half_range hchart
  have hlaw := assemble_slab_law hhalfBorel heligBorel hallocBorel hexposeBorel hprob
    hretained hfrozen hweights hencoding hextend hsurvival hfactor hmatchingBorel
    hpositive hfinite hconditional hdisintegration
  have hmass := assemble_mass_bounds hsplit hbridgeKernel hhalfBorel hhalfDepend hchart
    hhalfRange hhalfMeas hintersect hcrossLower hmidpoint hmassUpper
  have hins := assemble_insertion hprojection hsplit hresidual hchart hendpoint hmeshTail
    hinterval hfirstHalf hreversal hhalfBorel hcollision hnormalize hchecks hrows hunion
  have huse := assemble_usefulness sc hcutoff hobstacle htrial hsource hregularHalf hsmallTime husefulMarkov
  have hv := assemble_vulnerable hblock hhyperLaplace hhyperChernoff hshortage hcellProduct
    husefulAccess hregularHalf hdominate hprob hexpand
  have hparams := assemble_parameters sc hsc hroutes hrouteSelect huse hins certificate_monotonicity
    hthermalSelect hscaleThreshold hdensity
  have hsystem := assemble_slab_system htables hrows hmass hv hvulnerableParams
  have hcycle := hcycleReduce hlocalDisplacement hchart htables
  have hmoves := assemble_move_supply hadapter hlaw hprob htables hchecks hmass hins hrows hv
    hvulnerableParams hroutes hmatchModel hanalyticModel hrareModel hrouteModel hnumericModel
    hconstruct hsurgery hmarkov htransport hchi hcycle hgain
  have hscaled := assemble_scaled hmoves hamplify hnonempty hpc
  have hfreeEnergy := assemble_free_energy_dilation hheatTrace hL2Dilate hsmooth hclosure hform hminmax hheat
  have hdilate := assemble_dilation hpc hcfgDilate hfreeEnergy hcurvature
  exact ⟨assemble_headlines sc hsc hparams hscaled hnonempty hdilate hpc
    (hnormalizedVariance hpc hwinding) (hweak hupper hwinding),hlaw,hmass,hins,hsystem,hscaled⟩

end SFLean.Full.Torus
