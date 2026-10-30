module

public import SFLean.Full.Contrib.CC01.NCRI.Operators

@[expose] public section

namespace SFLean.Full.Contrib.CC01.NCRI

/-- The remaining scalar response calculation at the actual physical laws.
Its inputs separate untwisted heat identification, untwisted mass, and rotation.
The conclusion contains no concavity or nonnegative-inertia requirement. -/
def ScalarResponseFromTraceStatement : Prop :=
  SFLean.Full.Fix2.OP.ContainerHeatKernelStatementV2 →
  SFLean.Full.Fix2.OP.ContainerDiagonalTraceStatementV2 →
  SFLean.Full.Fix2.OP.ContainerRotatingDiagonalTraceStatementV2 →
    ScalarDeficitStatement

end SFLean.Full.Contrib.CC01.NCRI
