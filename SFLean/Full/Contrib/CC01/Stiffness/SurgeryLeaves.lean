module

public import SFLean.Full.Fix2.SGL.Assembly
public import SFLean.Full.Fix2.SGL.EnvironmentTransfer
public import SFLean.W.SGW007.PositiveTonelli
public import SFLean.W.SGW008.Fubini
public import SFLean.W.SGW009.SignedAverage
public import SFLean.W.SGW010.AbsoluteSections
public import SFLean.W.SGW011.CrossFiberEstimate
public import SFLean.W.SGW011.PairTransport
public import SFLean.W.SGW012.CrossBound
public import SFLean.W.SGW012.CrossEndpoint
public import SFLean.W.SGW013.GroupExpansion
public import SFLean.W.SGW013.Preservation
public import SFLean.W.SGW014.Acceptance
public import SFLean.W.SGW014.Disintegration
public import SFLean.W.SGW015.AcceptanceBound
public import SFLean.W.SGW016.FiberMixture
public import SFLean.W.SGW016.SameGroupIntegration
public import SFLean.W.SGW017.EndpointMoments
public import SFLean.W.SGW018.GroupGluing
public import SFLean.W.SGW018.OneGroupBound
public import SFLean.W.SGW019.NormalizeGroups
public import SFLean.W.SGW024.JointKernel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.Contrib.CC01.Stiffness

theorem global_surgery_leaves : SFLean.Full.Fix2.SGL.GlobalLeavesStatementV2 := by
  intro S
  exact ⟨SFLean.Full.W.SGW024.JointKernelStatement_holds S,
    SFLean.Full.W.SGW016.FiberMixtureStatement_holds S,
    SFLean.Full.W.SGW016.SameGroupIntegrationStatement_holds S,
    SFLean.Full.Fix2.SGL.environmentTransferV2 S,
    SFLean.Full.W.SGW017.EndpointMomentsStatement_holds S,
    SFLean.Full.W.SGW018.GroupGluingStatement_holds S,
    SFLean.Full.W.SGW018.OneGroupBoundStatement_holds S,
    SFLean.Full.W.SGW019.NormalizeGroupsStatement_holds S,
    SFLean.Full.W.SGW007.PositiveTonelliStatement_holds S,
    SFLean.Full.W.SGW008.L2MajorantStatement_holds S,
    SFLean.Full.W.SGW008.CenteredAbsoluteStatement_holds S,
    SFLean.Full.W.SGW008.CenteredAverageStatement_holds S,
    SFLean.Full.W.SGW010.AbsoluteSectionsStatement_holds S,
    SFLean.Full.W.SGW009.SignedAverageStatement_holds S,
    SFLean.Full.W.SGW011.PairTransportStatement_holds S,
    SFLean.Full.W.SGW011.CrossFiberEstimateStatement_holds S,
    SFLean.Full.W.SGW012.CrossEndpointStatement_holds S,
    SFLean.Full.W.SGW012.CrossBoundStatement_holds S,
    SFLean.Full.W.SGW013.GroupExpansionStatement_holds S,
    SFLean.Full.W.SGW013.PreservationStatement_holds S,
    SFLean.Full.W.SGW014.FinalDisintegrationStatement_holds S,
    SFLean.Full.W.SGW014.AcceptanceMassStatement_holds S,
    SFLean.Full.W.SGW015.AcceptanceBoundStatement_holds S⟩

end SFLean.Full.Contrib.CC01.Stiffness
