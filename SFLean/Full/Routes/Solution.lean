module

public import SFLean.Full.Routes.Challenge
public import SFLean.Full.Routes.Assemblies
public import SFLean.Full.Routes.DonorProofs

@[expose] public section

namespace SFLean.Full.Routes

theorem chapterSixFromNodes
    (hmetricZ : IntegerMetricStatement) (hmetricT : PeriodicMetricStatement)
    (hball : BallCountStatement) (hpart : ComponentPartitionStatement) (hspan : ComponentSpanStatement)
    (hcycles : CycleStepPartitionStatement) (hfunc : CycleFunctionalsStatement)
    (hiso : AreaIsoperimetricStatement) (hlarge : LargeAreaCycleStatement)
    (hshellb : ShellBoundsStatement) (hshellc : ShellConnectivityStatement) (hshellg : ShellGoodStatement)
    (hlift : SmallLiftStatement) (hclass : LiftClassificationStatement) (hliftfield : LiftFieldComponentStatement)
    (hanimals : AnimalCountStatement) (htail : AnimalTailStatement) (hexplored : ExploredAgreementStatement)
    (hscale : FreshScaleBoundStatement) (hrect : ResampledRectangleStatement)
    (hdensity : DyadicDensityDerivationStatement) (haffine : FreshAffineStatement)
    (huniformperiodic : UniformPeriodicIntervalStatement) (hfloor : DyadicLatticeDerivationStatement)
    (hgendensity : GeneralDyadicDensityStatement) (hgenfloor : GeneralDyadicFloorStatement)
    (hgenperiodic : GeneralDyadicPeriodicStatement)
    (hordered : OrderedMomentStepStatement) (hfirst : OrderedFirstMeanDerivationStatement)
    (hchord : ExpChordProductStatement) (hexcess : ExcessSummationStatement)
    (hwclose : WindingClosureStatement) (hwhom : WindingHomologyStatement) (hwlevels : WindingLevelsStatement)
    (haclose : AreaClosureStatement) (hasimple : AreaSimplicityStatement) (halevels : AreaLevelsStatement)
    (haarea : AreaNominalAreaStatement) (hamargin : AreaMarginStatement)
    (hseed : SeedLawsStatement) (hstat : StatisticsMeasurableStatement) (htransfer : TestTransferStatement)
    (hwdom : WindingTestDominanceStatement) (hadom : AreaTestDominanceStatement)
    (hwpoint : WindingPointwiseTestsStatement) (hapoint : AreaPointwiseTestsStatement)
    (hsoftsum : SoftTestSummationStatement) (hwconditional : WindingConditionalStepStatement)
    (haconditional : AreaConditionalStepStatement) (hwfuture : WindingFutureAssemblyStatement)
    (hafuture : AreaFutureAssemblyStatement) (hwroot : WindingRootMeanStatement) (haroot : AreaRootMeanStatement)
    (hwcorrected : WindingCorrectedStatement) (hwsupport : WindingDetourSupportStatement)
    (hwselect : WindingSelectionStatement) (hwdepend : WindingComponentDependenceStatement)
    (hacorrected : AreaCorrectedClosedGoodStatement) (halength : AreaCorrectedLengthStatement)
    (hacorrectedarea : AreaCorrectedAreaStatement) (hasupport : AreaCorrectedSupportStatement)
    (haselect : AreaSelectionStatement) (hadepend : AreaComponentDependenceStatement)
    (hwreject : WindingRejectTailStatement) (habudget : AreaBudgetTailStatement)
    (hanchor : AnchorTailStatement) (hreject : RejectionAssemblyStatement)
    (hmeas : AllFieldRouterMeasurableStatement)
    (hreconstruct : ListReconstructionStatement) (hmembership : FeasibleListMembershipStatement)
    (hforward : ZeroOverlapForwardStatement) (hreverse : ZeroOverlapReverseStatement)
    (hpair : NominalPairInjectionStatement) (hnewcell : NewCellLocalizationStatement)
    (hneighborhood : NeighborhoodChargeStatement) (hcharge : StabilityChargeAssemblyStatement)
    (hexpand : ComponentExpansionStatement) (hrarity : DisjointRarityExpectationStatement)
    (hproduct : CountableProductBoundStatement) (hactivity : AnimalActivityCountStatement)
    (hseries : SoftGeometricSeriesStatement) (hactivityassemble : ActivityAssemblyStatement)
    (htilt : TiltAveragingStatement) (hcauchy : MomentCauchyStatement) : ChapterSixStatement := by
  have hd := hdensity freshBlock_proved hscale hrect
  have hf := hfloor haffine hscale hd huniformperiodic
  have he := hexcess (hfirst hordered) hchord
  have hg := nominalGeometry hwclose hwhom hwlevels haclose hasimple halevels haarea hamargin
  have hm := nominalAssembly he htransfer hseed hstat hwdom hadom
    (hwfuture hwpoint hsoftsum hwconditional) (hafuture hapoint hsoftsum haconditional) hwroot haroot
  have hacost := areaTotalCost hacorrected halength hacorrectedarea
  have hr := routerAssembly windingOutputAssembly areaOutputAssembly hwcorrected hwsupport hwselect hwdepend
    hacost hasupport haselect hadepend hmeas
    (hreject hwreject habudget hanchor hwselect haselect hwcorrected hacost)
  have hs := stabilityAssembly hreconstruct hmembership hforward hreverse
    (hcharge hpair hnewcell hneighborhood)
  have hen := environmentAssembly hexpand hrarity hproduct (hactivityassemble hactivity hseries)
  have hfin := finalAssembly hen htilt hcauchy hseed hg hstat
  exact ⟨⟨⟨hmetricZ,hmetricT,hball,hpart,hspan⟩,hcycles,hfunc,⟨hiso,hlarge⟩,
      hshellb,hshellc,hshellg,hlift,hclass,hliftfield,hanimals,htail,hexplored⟩,
    ⟨noiseLaw_proved,velocityBounds_proved,freshBlock_proved,hd,hf.1,hf.2,
      hgendensity,hgenfloor,hgenperiodic⟩,
    he,⟨hg,hm⟩,hr,hs,hen,zetaLimit,hfin⟩

end SFLean.Full.Routes
