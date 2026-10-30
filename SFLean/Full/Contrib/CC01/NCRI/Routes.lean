module

public import SFLean.Full.Routes.Fix.Assembly
public import SFLean.Full.NCRI.RouteInputs
public import SFLean.W.RTW041.Metrics
public import SFLean.Full.Routes.Fix.Reuse.RTW010.MetricBounds
public import SFLean.W.RTW041.Components
public import SFLean.W.RTW021.CyclePartition
public import SFLean.W.RTW022.CycleFunctionals
public import SFLean.Full.Routes.Fix.Reuse.RTW026.Isoperimetric
public import SFLean.W.RTW027.ShellBounds
public import SFLean.W.RTW028.ShellConnectivity
public import SFLean.W.RTW070.Splice
public import SFLean.W.RTW031.SmallLift
public import SFLean.W.RTW032.LiftClassification
public import SFLean.W.RTW070.LiftField
public import SFLean.W.RTW010.AnimalCount
public import SFLean.W.RTW038.AnimalTail
public import SFLean.W.RTW114.Localization
public import SFLean.W.RTW093.FreshScaleBound
public import SFLean.W.RTW092.ResampledRectangle
public import SFLean.W.RTW094.DyadicDensity
public import SFLean.W.RTW061.FreshAffine
public import SFLean.W.RTW095.UniformPeriodicInterval
public import SFLean.W.RTW096.DyadicLattice
public import SFLean.W.RTW015.GeneralDyadic
public import SFLean.W.RTW014.ConditionalDensity
public import SFLean.W.RTW017.Transfer
public import SFLean.W.RTW018.GeneralDyadicPeriodic
public import SFLean.W.RTW058.Probability
public import SFLean.W.RTW088.OrderedFirstMean
public import SFLean.W.RTW059.ExpChordProduct
public import SFLean.W.RTW060.ExcessSummation
public import SFLean.W.RTW042.WindingClosure
public import SFLean.W.RTW043.WindingHomology
public import SFLean.W.RTW044.WindingLevels
public import SFLean.Full.Routes.Fix.Reuse.RTW045.AreaClosure
public import SFLean.W.RTW046.Simplicity
public import SFLean.Full.Routes.Fix.Reuse.RTW047.Counts
public import SFLean.Full.Routes.Fix.Reuse.RTW048.NominalArea
public import SFLean.W.RTW049.AreaMargin
public import SFLean.W.RTW063.SeedLaws
public import SFLean.W.RTW068.Measurability
public import SFLean.W.RTW069.TestTransfer
public import SFLean.W.RTW064.Dominance
public import SFLean.W.RTW065.Dominance
public import SFLean.W.RTW050.Pointwise
public import SFLean.W.RTW051.Pointwise
public import SFLean.W.RTW052.SoftTestSummation
public import SFLean.W.RTX004.AreaConditionalStep
public import SFLean.W.RTW055.WindingFuture
public import SFLean.W.RTW056.AreaFuture
public import SFLean.W.RTW066.WindingRootMean
public import SFLean.W.RTW067.AreaRootMean
public import SFLean.W.RTW071.Main
public import SFLean.W.RTW073.Selection
public import SFLean.W.RTW074.Proof
public import SFLean.W.RTW079.Support
public import SFLean.W.RTW080.AreaSelection
public import SFLean.W.RTW081.AreaComponentDependence
public import SFLean.W.RTW082.WindingReject
public import SFLean.W.RTW085.Rejection
public import SFLean.W.RTW084.Routers
public import SFLean.W.RTW112.FeasibleListMembership
public import SFLean.W.RTW113.ZeroOverlapForward
public import SFLean.W.RTW114.ZeroOverlapReverse
public import SFLean.W.RTW115.NominalPairInjection
public import SFLean.W.RTW116.NewCellLocalization
public import SFLean.W.RTW117.NeighborhoodCharge
public import SFLean.W.RTW107.StabilityCharge
public import SFLean.W.RTW006.ComponentExpansion
public import SFLean.W.RTW007.DisjointRarity
public import SFLean.W.RTW008.CountableProductBound
public import SFLean.W.RTW010.ActivityCount
public import SFLean.W.RTW011.SoftGeometricSeries
public import SFLean.W.RTW108.ActivityAssembly
public import SFLean.W.RTW013.Environment
public import SFLean.W.RTW003.L1Realization
public import SFLean.W.RTW012.ZetaWindow
public import SFLean.W.RTW005.H5Assembly

@[expose] public section

namespace SFLean.Full.Contrib.CC01.NCRI

theorem routing : SFLean.Full.NCRI.AreaRoutingStatement := by
  have hchapter : SFLean.Full.Routes.ChapterSixStatement :=
    SFLean.Full.Routes.Fix.chapterSixFromNodes_v2
      SFLean.Full.W.RTW041.IntegerMetricStatement_holds
      SFLean.Full.W.RTW041.PeriodicMetricStatement_holds
      SFLean.Full.Routes.Fix.Reuse.RTW010.ballCount
      SFLean.Full.W.RTW041.ComponentPartitionStatement_holds
      SFLean.Full.Routes.Fix.Reuse.RTW010.componentSpan
      SFLean.Full.W.RTW021.CycleStepPartitionStatement_holds
      SFLean.Full.W.RTW022.CycleFunctionalsStatement_holds
      SFLean.Full.Routes.Fix.Reuse.RTW026.AreaIsoperimetricStatement_holds
      SFLean.Full.W.RTW027.ShellBoundsStatement_holds
      SFLean.Full.W.RTW028.ShellConnectivityStatement_holds
      SFLean.Full.W.RTW070.shell_good
      SFLean.Full.W.RTW031.SmallLiftStatement_holds
      SFLean.Full.W.RTW032.LiftClassificationStatement_holds
      SFLean.Full.W.RTW070.lift_field_component
      SFLean.Full.W.RTW010.animalCount
      SFLean.Full.W.RTW038.AnimalTailStatement_holds
      SFLean.Full.W.RTW114.exploredAgreement
      SFLean.Full.W.RTW093.FreshScaleBoundStatement_holds
      SFLean.Full.W.RTW092.ResampledRectangleStatement_holds
      SFLean.Full.W.RTW094.DyadicDensityDerivationStatement_holds
      SFLean.Full.W.RTW061.FreshAffineStatement_holds
      SFLean.Full.W.RTW095.UniformPeriodicIntervalStatement_holds
      SFLean.Full.W.RTW096.DyadicLatticeDerivationStatement_holds
      SFLean.Full.W.RTW015.GeneralDyadicDominationStatement_holds
      SFLean.Full.W.RTW014.ConditionalDensityFromDominationStatement_holds
      SFLean.Full.W.RTW017.GeneralDyadicFloorStatement_holds
      SFLean.Full.W.RTW018.GeneralDyadicPeriodicStatement_holds
      SFLean.Full.W.RTW058.OrderedMomentStepStatement_holds
      SFLean.Full.W.RTW088.OrderedFirstMeanDerivationStatement_holds
      SFLean.Full.W.RTW059.ExpChordProductStatement_holds
      SFLean.Full.W.RTW060.ExcessSummationStatement_holds
      SFLean.Full.W.RTW042.WindingClosureStatement_holds
      SFLean.Full.W.RTW043.WindingHomologyStatement_holds
      SFLean.Full.W.RTW044.WindingLevelsStatement_holds
      SFLean.Full.Routes.Fix.Reuse.RTW045.AreaClosureStatement_holds
      SFLean.Full.W.RTW046.AreaSimplicityStatement_holds
      SFLean.Full.Routes.Fix.Reuse.RTW047.AreaLevelsStatement_holds
      SFLean.Full.Routes.Fix.Reuse.RTW048.AreaNominalAreaStatement_holds
      SFLean.Full.W.RTW049.AreaMarginStatement_holds
      SFLean.Full.W.RTW063.SeedLawsStatement_holds
      SFLean.Full.W.RTW068.StatisticsMeasurableStatement_holds
      SFLean.Full.W.RTW069.TestTransferStatement_holds
      SFLean.Full.W.RTW064.WindingTestDominanceStatement_holds
      SFLean.Full.W.RTW065.AreaTestDominanceStatement_holds
      SFLean.Full.W.RTW050.WindingPointwiseTestsStatement_holds
      SFLean.Full.W.RTW051.AreaPointwiseTestsStatement_holds
      SFLean.Full.W.RTW052.SoftTestSummationStatement_holds
      SFLean.Full.W.RTX004.AreaConditionalStepStatement_holds
      SFLean.Full.W.RTW055.WindingFutureAssemblyStatement_holds
      SFLean.Full.W.RTW056.AreaFutureAssemblyStatement_holds
      SFLean.Full.W.RTW066.WindingRootMeanStatement_holds
      SFLean.Full.W.RTW067.AreaRootMeanStatement_holds
      SFLean.Full.W.RTW071.WindingDetourSupportStatement_holds
      SFLean.Full.W.RTW073.WindingSelectionStatement_holds
      SFLean.Full.W.RTW074.WindingComponentDependenceStatement_holds
      SFLean.Full.W.RTW079.AreaCorrectedSupportStatement_holds
      SFLean.Full.W.RTW080.AreaSelectionStatement_holds
      SFLean.Full.W.RTW081.AreaComponentDependenceStatement_holds
      SFLean.Full.W.RTW082.WindingRejectTailStatement_holds
      SFLean.Full.W.RTW085.RejectionAssemblyStatement_holds
      SFLean.Full.W.RTW084.AllFieldRouterMeasurableStatement_holds
      SFLean.Full.W.RTW112.listReconstruction
      SFLean.Full.W.RTW112.FeasibleListMembershipStatement_holds
      SFLean.Full.W.RTW113.ZeroOverlapForwardStatement_holds
      SFLean.Full.W.RTW114.ZeroOverlapReverseStatement_holds
      SFLean.Full.W.RTW115.NominalPairInjectionStatement_holds
      SFLean.Full.W.RTW116.NewCellLocalizationStatement_holds
      SFLean.Full.W.RTW117.NeighborhoodChargeStatement_holds
      SFLean.Full.W.RTW107.StabilityChargeAssemblyStatement_holds
      SFLean.Full.W.RTW006.ComponentExpansionStatement_holds
      SFLean.Full.W.RTW007.DisjointRarityExpectationStatement_holds
      SFLean.Full.W.RTW008.CountableProductBoundStatement_holds
      SFLean.Full.W.RTW010.AnimalActivityCountStatement_holds
      SFLean.Full.W.RTW011.SoftGeometricSeriesStatement_holds
      SFLean.Full.W.RTW108.ActivityAssemblyStatement_holds
      SFLean.Full.W.RTW013.TiltAveragingStatement_holds
      SFLean.Full.W.RTW013.MomentCauchyStatement_holds
  exact SFLean.Full.NCRI.area_routing_of_package
    (SFLean.Full.Routes.Fix.h5FromNodes_v2 hchapter
      SFLean.Full.W.RTW063.SeedLawsStatement_holds
      SFLean.Full.W.RTW068.StatisticsMeasurableStatement_holds
      SFLean.Full.W.RTW003.L1RealizationStatement_holds
      SFLean.Full.W.RTW012.ZetaWindowStatement_holds
      SFLean.Full.W.RTW005.H5AssemblyStatement_holds)

end SFLean.Full.Contrib.CC01.NCRI
