module

public import SFLean.Full.Operators.Fix.Generic
public import SFLean.Full.Operators.Fix.Reuse.OPW005.TorusTestLinearity
public import SFLean.Full.Operators.Fix.Reuse.OPW006.ContainerTestLinearity
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective
public import SFLean.Full.Operators.Fix.Reuse.OPW008.ScalarInjective
public import SFLean.Full.Operators.Fix.Reuse.OPW011.InfiniteDimension
public import SFLean.Full.Operators.Fix.Reuse.OPW012.InfiniteDimension

@[expose] public section

namespace SFLean.Full.Operators.Fix

theorem testLinearity_v2_holds : TestLinearityStatementV2 :=
  ⟨Reuse.OPW005.TorusTestLinearityStatement_holds, Reuse.OPW006.ContainerTestLinearityStatement_holds⟩

theorem scalarInjective_v2_holds : ScalarInjectiveStatementV2 :=
  ⟨Reuse.OPW007.TorusScalarInjectiveStatement_holds, Reuse.OPW008.ContainerScalarInjectiveStatement_holds⟩

theorem infiniteFormDimension_v2_holds : InfiniteFormDimensionStatementV2 :=
  ⟨Reuse.OPW011.TorusInfiniteDimensionStatement_holds, Reuse.OPW012.ContainerInfiniteDimensionStatement_holds⟩

end SFLean.Full.Operators.Fix
