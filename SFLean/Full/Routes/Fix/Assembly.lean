module

public import SFLean.Full.Routes.Solution
public import SFLean.Full.Routes.Fix.AreaClosed
public import SFLean.Full.Routes.Fix.WindingClosed
public import SFLean.Full.Routes.Fix.RejectionTails

@[expose] public section

namespace SFLean.Full.Routes.Fix

theorem chapterSixFromNodes_v2
    (hmetricZ : IntegerMetricStatement) (hmetricT : PeriodicMetricStatement)
    (hball : BallCountStatement) (hpart : ComponentPartitionStatement) (hspan : ComponentSpanStatement)
    (hcycles : CycleStepPartitionStatement) (hfunc : CycleFunctionalsStatement)
    (hiso : AreaIsoperimetricStatement) (hshellb : ShellBoundsStatement) (hshellc : ShellConnectivityStatement) (hshellg : ShellGoodStatement)
    (hlift : SmallLiftStatement) (hclass : LiftClassificationStatement) (hliftfield : LiftFieldComponentStatement)
    (hanimals : AnimalCountStatement) (htail : AnimalTailStatement) (hexplored : ExploredAgreementStatement)
    (hscale : FreshScaleBoundStatement) (hrect : ResampledRectangleStatement)
    (hdensity : DyadicDensityDerivationStatement) (haffine : FreshAffineStatement)
    (huniformperiodic : UniformPeriodicIntervalStatement) (hfloor : DyadicLatticeDerivationStatement)
    (hdom : GeneralDyadicDominationStatement) (hconvert : ConditionalDensityFromDominationStatement) (hgenfloor : GeneralDyadicFloorStatement)
    (hgenperiodic : GeneralDyadicPeriodicStatement)
    (hordered : OrderedMomentStepStatement) (hfirst : OrderedFirstMeanDerivationStatement)
    (hchord : ExpChordProductStatement) (hexcess : ExcessSummationStatement)
    (hwclose : WindingClosureStatement) (hwhom : WindingHomologyStatement) (hwlevels : WindingLevelsStatement)
    (haclose : AreaClosureStatement) (hasimple : AreaSimplicityStatement) (halevels : AreaLevelsStatement)
    (haarea : AreaNominalAreaStatement) (hamargin : AreaMarginStatement)
    (hseed : SeedLawsStatement) (hstat : StatisticsMeasurableStatement) (htransfer : TestTransferStatement)
    (hwdom : WindingTestDominanceStatement) (hadom : AreaTestDominanceStatement)
    (hwpoint : WindingPointwiseTestsStatement) (hapoint : AreaPointwiseTestsStatement)
    (hsoftsum : SoftTestSummationStatement)
    (haconditional : AreaConditionalStepStatement) (hwfuture : WindingFutureAssemblyStatement)
    (hafuture : AreaFutureAssemblyStatement) (hwroot : WindingRootMeanStatement) (haroot : AreaRootMeanStatement) (hwsupport : WindingDetourSupportStatement)
    (hwselect : WindingSelectionStatement) (hwdepend : WindingComponentDependenceStatement)
    (hasupport : AreaCorrectedSupportStatement)
    (haselect : AreaSelectionStatement) (hadepend : AreaComponentDependenceStatement)
    (hwreject : WindingRejectTailStatement) (hreject : RejectionAssemblyStatement)
    (hmeas : AllFieldRouterMeasurableStatement)
    (hreconstruct : ListReconstructionStatement) (hmembership : FeasibleListMembershipStatement)
    (hforward : ZeroOverlapForwardStatement) (hreverse : ZeroOverlapReverseStatement)
    (hpair : NominalPairInjectionStatement) (hnewcell : NewCellLocalizationStatement)
    (hneighborhood : NeighborhoodChargeStatement) (hcharge : StabilityChargeAssemblyStatement)
    (hexpand : ComponentExpansionStatement) (hrarity : DisjointRarityExpectationStatement)
    (hproduct : CountableProductBoundStatement) (hactivity : AnimalActivityCountStatement)
    (hseries : SoftGeometricSeriesStatement) (hactivityassemble : ActivityAssemblyStatement)
    (htilt : TiltAveragingStatement) (hcauchy : MomentCauchyStatement) : ChapterSixStatement := by
  have hlarge := largeAreaCycle_v2 hiso hfunc hcycles
  have hgendensity := generalDyadicDensity_v2 hdom hconvert
  have hwconditional := windingConditionalStep_v2 hgenperiodic hwpoint hsoftsum
  have hwcorrected := windingCorrected_holds_v2
  have hacorrected := areaCorrectedClosedGood_holds_v2
  have halength := areaCorrectedLength_holds_v2
  have hacorrectedarea := areaCorrectedArea_holds_v2
  obtain ⟨habudget, hanchor⟩ := areaRejectionTails_v2 htail hshellb hspan hball haclose
  exact SFLean.Full.Routes.chapterSixFromNodes
    hmetricZ hmetricT hball hpart hspan hcycles
    hfunc hiso hlarge hshellb hshellc hshellg
    hlift hclass hliftfield hanimals htail hexplored
    hscale hrect hdensity haffine huniformperiodic hfloor
    hgendensity hgenfloor hgenperiodic hordered hfirst hchord
    hexcess hwclose hwhom hwlevels haclose hasimple
    halevels haarea hamargin hseed hstat htransfer
    hwdom hadom hwpoint hapoint hsoftsum hwconditional
    haconditional hwfuture hafuture hwroot haroot hwcorrected
    hwsupport hwselect hwdepend hacorrected halength hacorrectedarea
    hasupport haselect hadepend hwreject habudget hanchor
    hreject hmeas hreconstruct hmembership hforward hreverse
    hpair hnewcell hneighborhood hcharge hexpand hrarity
    hproduct hactivity hseries hactivityassemble htilt hcauchy

def ChapterSixAssemblyStatementV2 : Prop :=
  IntegerMetricStatement →
  PeriodicMetricStatement →
  BallCountStatement →
  ComponentPartitionStatement →
  ComponentSpanStatement →
  CycleStepPartitionStatement →
  CycleFunctionalsStatement →
  AreaIsoperimetricStatement →
  ShellBoundsStatement →
  ShellConnectivityStatement →
  ShellGoodStatement →
  SmallLiftStatement →
  LiftClassificationStatement →
  LiftFieldComponentStatement →
  AnimalCountStatement →
  AnimalTailStatement →
  ExploredAgreementStatement →
  FreshScaleBoundStatement →
  ResampledRectangleStatement →
  DyadicDensityDerivationStatement →
  FreshAffineStatement →
  UniformPeriodicIntervalStatement →
  DyadicLatticeDerivationStatement →
  GeneralDyadicDominationStatement →
  ConditionalDensityFromDominationStatement →
  GeneralDyadicFloorStatement →
  GeneralDyadicPeriodicStatement →
  OrderedMomentStepStatement →
  OrderedFirstMeanDerivationStatement →
  ExpChordProductStatement →
  ExcessSummationStatement →
  WindingClosureStatement →
  WindingHomologyStatement →
  WindingLevelsStatement →
  AreaClosureStatement →
  AreaSimplicityStatement →
  AreaLevelsStatement →
  AreaNominalAreaStatement →
  AreaMarginStatement →
  SeedLawsStatement →
  StatisticsMeasurableStatement →
  TestTransferStatement →
  WindingTestDominanceStatement →
  AreaTestDominanceStatement →
  WindingPointwiseTestsStatement →
  AreaPointwiseTestsStatement →
  SoftTestSummationStatement →
  AreaConditionalStepStatement →
  WindingFutureAssemblyStatement →
  AreaFutureAssemblyStatement →
  WindingRootMeanStatement →
  AreaRootMeanStatement →
  WindingDetourSupportStatement →
  WindingSelectionStatement →
  WindingComponentDependenceStatement →
  AreaCorrectedSupportStatement →
  AreaSelectionStatement →
  AreaComponentDependenceStatement →
  WindingRejectTailStatement →
  RejectionAssemblyStatement →
  AllFieldRouterMeasurableStatement →
  ListReconstructionStatement →
  FeasibleListMembershipStatement →
  ZeroOverlapForwardStatement →
  ZeroOverlapReverseStatement →
  NominalPairInjectionStatement →
  NewCellLocalizationStatement →
  NeighborhoodChargeStatement →
  StabilityChargeAssemblyStatement →
  ComponentExpansionStatement →
  DisjointRarityExpectationStatement →
  CountableProductBoundStatement →
  AnimalActivityCountStatement →
  SoftGeometricSeriesStatement →
  ActivityAssemblyStatement →
  TiltAveragingStatement →
  MomentCauchyStatement →
  ChapterSixStatement

theorem chapterSixAssembly_v2 : ChapterSixAssemblyStatementV2 := chapterSixFromNodes_v2

def H5AssemblyStatementV2 : Prop :=
  ChapterSixStatement → SeedLawsStatement → StatisticsMeasurableStatement →
    L1RealizationStatement → ZetaWindowStatement → H5AssemblyStatement → H5PackageStatement

theorem h5FromNodes_v2 : H5AssemblyStatementV2 := by
  intro hchapter hseed hstat hrealize hwindow hassemble
  obtain ⟨_, _, _, ⟨hg, hm⟩, hr, hs, _, _, hfinal⟩ := hchapter
  exact hassemble hrealize hr hg hseed hstat hs hm
    (finiteRejection_v2 hseed hr.2.2.1 hr.2.2.2) hfinal hwindow

end SFLean.Full.Routes.Fix
