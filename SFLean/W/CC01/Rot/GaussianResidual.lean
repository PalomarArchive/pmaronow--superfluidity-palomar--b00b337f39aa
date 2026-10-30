module

public import SFLean.Full.Contrib.CC01.Rot.EndpointIdentity
public import SFLean.Full.Contrib.CC01.Rot.Solution
public import SFLean.W.CC01.Rot.SymmetricWeak

@[expose] public section

namespace SFLean.Full.W.CC01.Rot

theorem gaussianTaylorLimit_of_endpointGradient
    (hgradient : SFLean.Full.Contrib.CC01.Rot.EndpointGradientLimitStatement) :
    SFLean.Full.Contrib.CC01.Rot.GaussianTaylorLimitStatement :=
  SFLean.Full.Contrib.CC01.Rot.gaussianTaylorLimit_of_endpointGradient hgradient

theorem rotating_trace_of_endpointGradient
    (hgradient : SFLean.Full.Contrib.CC01.Rot.EndpointGradientLimitStatement) :
    SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2 :=
  SFLean.Full.Contrib.CC01.Rot.rotating_trace_of_leaves
    (gaussianTaylorLimit_of_endpointGradient hgradient) symmetricWeakEigen_holds

/-- Conditional export with one explicitly stated Gaussian integration input. -/
theorem gaussianTaylorLimit_of_endpointIdentity
    (hidentity : SFLean.Full.Contrib.CC01.Rot.EndpointFirstMomentIdentityStatement) :
    SFLean.Full.Contrib.CC01.Rot.GaussianTaylorLimitStatement :=
  SFLean.Full.Contrib.CC01.Rot.gaussianTaylorLimit_of_endpointIdentity hidentity

theorem rotating_trace_of_endpointIdentity
    (hidentity : SFLean.Full.Contrib.CC01.Rot.EndpointFirstMomentIdentityStatement) :
    SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2 :=
  SFLean.Full.Contrib.CC01.Rot.rotating_trace_of_leaves
    (gaussianTaylorLimit_of_endpointIdentity hidentity) symmetricWeakEigen_holds

end SFLean.Full.W.CC01.Rot
