module

public import SFLean.Full.Contrib.CC01.Stiffness.Correlation
public import SFLean.Full.Contrib.CC01.Stiffness.Residuals
public import SFLean.Full.Contrib.CC01.Stiffness.Routes
public import SFLean.Full.Contrib.CC01.Stiffness.Slabs
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.Full.Fix2.LTOR.Assembly
public import SFLean.Full.Release.Winding.Package
public import SFLean.Full.Torus.Easy
public import SFLean.W.F2LTO004.HalfProbabilities
public import SFLean.W.F2LTO005.TorusMass
public import SFLean.W.F2LTO006.Intersection
public import SFLean.W.F2LTO006.Midpoint
public import SFLean.W.F2LTO009.TrialBorel
public import SFLean.W.F2LTO010.Result
public import SFLean.W.F2LTO011.Obstacle
public import SFLean.W.F2LTO012.TrialBounds
public import SFLean.W.F2LTO013.UsefulMarkov
public import SFLean.W.F2LTO014.Accessible
public import SFLean.W.F2LTO015.Shortage
public import SFLean.W.F2LTO020.WindingGain
public import SFLean.W.F2LTO022.Chernoff
public import SFLean.W.F2LTO022.Deterministic
public import SFLean.W.F2LTO022.Sampling
public import SFLean.W.F2LTO023.KernelMarkov
public import SFLean.W.F2LTO023.ParameterBounds
public import SFLean.W.F2LTO024.Coordinates
public import SFLean.W.F2LTO026.Support
public import SFLean.W.F2LTO027.RareBridge
public import SFLean.W.F2LTO028.Bridge
public import SFLean.W.F2LTO029.SurgeryNumerics
public import SFLean.W.F2LTO031.Transport
public import SFLean.W.LTX001.LocalEndpoint
public import SFLean.W.LTX002.Winding
public import SFLean.W.LTX003.MeasureScaling
public import SFLean.W.LTX004.SmoothRescaling
public import SFLean.W.LTX005.ClosureDilation
public import SFLean.W.LTX006.TwistedFormDilation
public import SFLean.W.LTX007.MinmaxDilation
public import SFLean.W.LTX009.HalfEvents
public import SFLean.W.LTX010.Eligibility
public import SFLean.W.LTX011.Allocation
public import SFLean.W.LTX012.ExposureBorel
public import SFLean.W.LTX013.Probability
public import SFLean.W.LTX014.RetainedEligibility
public import SFLean.W.LTX015.FrozenEligibility
public import SFLean.W.LTX016.AllocationWeight
public import SFLean.W.LTX018.PermutationExtension
public import SFLean.W.LTX021.Matching
public import SFLean.W.LTX022.FiniteNormalizer
public import SFLean.W.LTX023.PositiveNormalizer
public import SFLean.W.LTX024.ConditionalKernel
public import SFLean.W.LTX025.Disintegration
public import SFLean.W.LTX030.IntervalCollision
public import SFLean.W.LTX032.FirstHalfCollision
public import SFLean.W.LTX033.BridgeReversal
public import SFLean.W.LTX034.Assembly
public import SFLean.W.LTX035.CollisionNormalization
public import SFLean.W.LTX037.EventBounds
public import SFLean.W.LTX037.MeshTail
public import SFLean.W.LTX037.ResidualMoment
public import SFLean.W.LTX037.Union
public import SFLean.W.LTX039.NormalizedVariance
public import SFLean.W.LTX040.WeakVarianceTransfer
public import SFLean.W.LTX041.HalfDependence
public import SFLean.W.LTX041.Tables
public import SFLean.W.LTX042.LocalChart
public import SFLean.W.LTX043.DistantAvoidance
public import SFLean.W.LTX043.Range
public import SFLean.W.LTX044.Nearby
public import SFLean.W.LTX044.Survival
public import SFLean.W.LTX048.Upper
public import SFLean.W.LTX049.LocalScales
public import SFLean.W.LTX049.RouteSelection
public import SFLean.W.LTX050.DensitySelection
public import SFLean.W.LTX051.SourceEligibleCount
public import SFLean.W.LTX056.Hypergeometric
public import SFLean.W.LTX058.BlockUniform
public import SFLean.W.LTX067.Halves
public import SFLean.W.LTX074.CanonicalConstruction
public import SFLean.W.LTX079.Packing
public import SFLean.W.LTX080.Configuration
public import SFLean.W.LTX080.HeatDilation
public import SFLean.W.PATH024.Geometry
public import SFLean.W.SLW003.FullObservableMoments

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CC01.Stiffness

open SFLean.Full.Fix2.LTOR

theorem headline
    (hfactor : SFLean.Full.Torus.DensityFactorizationStatement)
    (hadapter : SFLean.Full.Fix2.LTOR.AdapterConstructionStatementV2)
    (hraw : MatchingRawIdentificationStatement)
    (hlike : SurgeryLikelihoodMeasurableStatement)
    (sc : SFLean.Skeleton.Spatial) : HeadlineStatementV2 sc := by
  intro hsc
  exact (assemble_from_nodes_v2 sc
    SFLean.Full.Defs.Paths.OAIBridge.bridge_projection
    SFLean.Full.W.SLW003.euclidean_bridge_split
    SFLean.Full.W.PATH024.measurable_euclideanBridge
    route_package
    (surgery_from_likelihood hlike)
    stiffness_pc
    SFLean.Full.Contrib.CC01.normal_heat
    SFLean.Full.Release.Winding.thm_id_subgaussian
    SFLean.Full.Release.Winding.universal_scaling_upper
    SFLean.Full.W.LTX009.HalfEventsBorelStatement_holds
    SFLean.Full.W.LTX010.EligibilityBorelStatement_holds
    SFLean.Full.W.LTX011.AllocationBorelStatement_holds
    SFLean.Full.W.LTX012.ExposureBorelStatement_holds
    SFLean.Full.W.LTX013.SlabProbabilityStatement_holds
    SFLean.Full.W.LTX014.RetainedEligibilityInvariantStatement_holds
    SFLean.Full.W.LTX015.FrozenEligibilityInvariantStatement_holds
    SFLean.Full.W.LTX016.AllocationWeightInvariantStatement_holds
    SFLean.Full.W.F2LTO024.fiberEncoding
    SFLean.Full.W.LTX018.PermutationExtensionStatement_holds
    hfactor
    SFLean.Full.W.LTX021.MatchingKernelBorelStatement_holds
    SFLean.Full.W.LTX022.FiniteNormalizerStatement_holds
    SFLean.Full.W.LTX023.PositiveNormalizerStatement_holds
    SFLean.Full.W.LTX024.ConditionalKernelStatement_holds
    SFLean.Full.W.LTX025.ConditionalDisintegrationStatement_holds
    SFLean.Full.W.LTX041.TableValidityStatement_holds
    SFLean.Full.W.LTX041.HalfDependenceStatement_holds
    SFLean.Full.W.LTX067.regular_to_half
    SFLean.Full.W.LTX042.LocalChartStatement_holds
    SFLean.Full.W.LTX043.RangeStatement_holds
    SFLean.Full.W.LTX043.DistantAvoidanceStatement_holds
    SFLean.Full.W.LTX044.SurvivalFactorizationBridgeStatement_holds
    SFLean.Full.W.LTX044.NearbyRowsStatement_holds
    SFLean.Full.W.F2LTO004.HalfProbabilitiesBorelStatementV2_holds
    SFLean.Full.W.F2LTO004.HalfProbabilitiesRangeStatementV2_holds
    SFLean.Full.W.F2LTO006.CrossSuccessIntersectionStatementV2_holds
    SFLean.Full.W.F2LTO006.CrossedMidpointLowerStatementV2_holds
    SFLean.Full.W.F2LTO005.MidpointFactorizationStatementV2_holds
    SFLean.Full.W.LTX048.UniversalMassUpperStatement_holds
    SFLean.Full.W.LTX037.PairChecksBorelStatement_holds
    SFLean.Full.W.LTX037.EndpointWindowsStatement_holds
    SFLean.Full.W.LTX037.ResidualThirdMomentStatement_holds
    SFLean.Full.W.LTX030.IntervalCollisionStatement_holds
    SFLean.Full.W.LTX037.MeshTailStatement_holds
    SFLean.Full.W.LTX032.FirstHalfCollisionStatement_holds
    SFLean.Full.W.LTX033.BridgeReversalStatement_holds
    SFLean.Full.W.LTX034.CollisionReversalAssemblyStatement_holds
    SFLean.Full.W.LTX035.CollisionNormalizationStatement_holds
    SFLean.Full.W.LTX037.InsertionUnionStatement_holds
    SFLean.Full.W.LTX051.SourceEligibleCountStatement_holds
    SFLean.Full.W.F2LTO009.TrialBorelStatementV2_holds
    (SFLean.Full.W.F2LTO010.FreeTrialCutoffStatementV2_holds sc)
    (SFLean.Full.W.F2LTO011.AveragedObstacleStatementV2_holds sc)
    (SFLean.Full.W.F2LTO012.SmallTimeFailureStatementV2_holds sc)
    SFLean.Full.W.F2LTO013.UsefulMarkovStatementV2_holds
    SFLean.Full.W.LTX056.HypergeometricLaplaceStatement_holds
    SFLean.Full.W.F2LTO022.hypergeometric_chernoff
    SFLean.Full.W.LTX058.BlockUniformStatement_holds
    SFLean.Full.W.F2LTO014.UsefulAccessibleStatementV2_holds
    SFLean.Full.W.F2LTO015.ConditionalShortageStatementV2_holds
    SFLean.Full.W.F2LTO022.vulnerable_domination
    SFLean.Full.W.F2LTO022.conditional_cell_product
    CorrelatedCertificateExpansionStatementV2_holds
    SFLean.Full.W.LTX049.RouteSelectionStatement_holds
    SFLean.Full.W.LTX049.LocalScaleThresholdStatement_holds
    SFLean.Full.W.LTX050.DensitySelectionStatement_holds
    hadapter
    (matching_bridge hraw)
    (SFLean.Full.W.F2LTO026.analytic_bridge_of_slab_probability SFLean.Full.W.LTX013.SlabProbabilityStatement_holds)
    SFLean.Full.W.F2LTO027.RareModelBridgeStatementV2_holds
    SFLean.Full.W.F2LTO028.RouteModelBridgeStatementV2_holds
    SFLean.Full.W.F2LTO029.SurgeryNumericsBridgeStatementV2_holds
    SFLean.Full.W.LTX074.CanonicalConstructionBridgeStatement_holds
    SFLean.Full.W.F2LTO023.KernelMarkovBridgeStatementV2_holds
    SFLean.Full.W.F2LTO031.KernelTransportBridgeStatementV2_holds
    SFLean.Full.W.F2LTO023.ChiComparisonBridgeStatementV2_holds
    SFLean.Full.W.LTX001.LocalEndpointDisplacementStatement_holds
    SFLean.Full.W.LTX002.WindingCycleReductionStatement_holds
    SFLean.Full.W.F2LTO020.WindingGainBridgeStatementV2_holds
    SFLean.Full.W.F2LTO023.VulnerableParameterBridgeStatementV2_holds
    amplification
    SFLean.Full.W.LTX079.ScaledNonemptyStatement_holds
    SFLean.Full.W.LTX080.ConfigurationDilationStatement_holds
    SFLean.Full.W.LTX003.L2DilationStatement_holds
    SFLean.Full.W.LTX004.SmoothDilationStatement_holds
    SFLean.Full.W.LTX005.ClosureDilationStatement_holds
    SFLean.Full.W.LTX006.TwistedFormDilationStatement_holds
    SFLean.Full.W.LTX007.MinmaxDilationStatement_holds
    SFLean.Full.W.LTX080.HeatDilationStatement_holds
    SFLean.Full.Torus.curvature_dilation
    SFLean.Full.W.LTX039.NormalizedVarianceBridgeStatement_holds
    SFLean.Full.W.LTX040.WeakVarianceTransferStatement_holds
    hsc).1 hsc

end SFLean.Full.Contrib.CC01.Stiffness
