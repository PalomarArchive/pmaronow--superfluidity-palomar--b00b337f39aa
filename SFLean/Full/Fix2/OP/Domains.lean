module

public import SFLean.Full.Operators.Fix.Domains

@[expose] public section

/-! Closed physical tasks replacing the three free domain predicates. -/
noncomputable section
set_option autoImplicit false
open Set
open SFLean.Full.Operators

namespace SFLean.Full.Fix2.OP

def TestLinearityStatementV2 : Prop :=
  TorusTestLinearityStatement ∧ ContainerTestLinearityStatement

def ScalarInjectiveStatementV2 : Prop :=
  TorusScalarInjectiveStatement ∧ ContainerScalarInjectiveStatement

def InfiniteFormDimensionStatementV2 : Prop :=
  TorusInfiniteDimensionStatement ∧ ContainerInfiniteDimensionStatement

theorem testLinearityV2 : TestLinearityStatementV2 :=
  Fix.testLinearity_v2_holds

theorem scalarInjectiveV2 : ScalarInjectiveStatementV2 :=
  Fix.scalarInjective_v2_holds

theorem infiniteFormDimensionV2 : InfiniteFormDimensionStatementV2 :=
  Fix.infiniteFormDimension_v2_holds

theorem kineticClosedTransferFromV2
    (hlinear : TestLinearityStatementV2) (hinjective : ScalarInjectiveStatementV2) :
    (∀ N L a, IsClosedForm (torusFormDomain N L a) kinetic) ∧
    (∀ N U a, IsClosedForm (containerFormDomain N U a) kinetic) := by
  constructor
  · intro N L a
    exact kineticClosedTransfer _ (hlinear.1 N L a) (hinjective.1 N L a)
  · intro N U a
    exact kineticClosedTransfer _ (hlinear.2 N U a) (hinjective.2 N U a)

theorem torusClosedFormsFromV2
    (hl : TestLinearityStatementV2) (hi : ScalarInjectiveStatementV2)
    (hc : TorusTwistComparisonStatement) (ht : TorusClosedTwistTransferStatement)
    (hp : TorusFormPairStatement) : TorusClosedFormsStatement :=
  torusClosedForms hl.1 hi.1 hc ht hp

theorem containerClosedFormsFromV2
    (hl : TestLinearityStatementV2) (hi : ScalarInjectiveStatementV2)
    (hb : ContainerAngularBoundStatement) (ht : ContainerClosedRotationTransferStatement)
    (hp : ContainerRotatingPairStatement) : ContainerClosedFormsStatement :=
  containerClosedForms hl.2 hi.2 hb ht hp

theorem containerCompactEmbeddingFromV2
    (hl : TestLinearityStatementV2) (hcube : ContainingCubeStatement)
    (hmono : ContainerDomainMonotonicityStatement) (hc : CubeCompactEmbeddingStatement)
    (hr : ∀ N, CompactEmbeddingRestrictionStatement
      (H := ContainerL2 N) (ι := Direction N)) :
    ∀ N U a, Bornology.IsBounded U → HasCompactFormEmbedding (containerFormDomain N U a) :=
  containerCompactEmbedding hl.2 hcube hmono hc hr

end SFLean.Full.Fix2.OP
