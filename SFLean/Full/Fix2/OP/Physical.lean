module

public import SFLean.Full.Fix2.OP.Heat

@[expose] public section

/-! Complete L2 specializations of the corrected construction assemblies. -/
noncomputable section
set_option autoImplicit false
open SFLean.Full.Operators

namespace SFLean.Full.Fix2.OP

theorem torusOperatorFromV2 (hcore : TorusClosedFormsStatement)
    (hrep : ∀ N L, FormRepresentationStatementV2 (H := TorusL2 N L) (ι := Direction N))
    (hc : TorusCompactEmbeddingStatement) : TorusOperatorStatement :=
  torusOperator hcore hrep hc

theorem containerOperatorFromV2 (hcore : ContainerClosedFormsStatement)
    (hrep : ∀ N, FormRepresentationStatementV2 (H := ContainerL2 N) (ι := Direction N))
    (hc : ∀ N U a, Bornology.IsBounded U →
      HasCompactFormEmbedding (containerFormDomain N U a)) : ContainerOperatorStatement :=
  containerOperator hcore hrep hc

theorem containerKineticOperatorFromV2 (hcore : ContainerClosedFormsStatement)
    (hrep : ∀ N, FormRepresentationStatementV2 (H := ContainerL2 N) (ι := Direction N))
    (hc : ∀ N U a, Bornology.IsBounded U →
      HasCompactFormEmbedding (containerFormDomain N U a)) : ContainerKineticOperatorStatement :=
  containerKineticOperator hcore hrep hc

theorem torusHeatOperatorFromV2 (hcore : TorusClosedFormsStatement)
    (hspec : TorusMinmaxSpectrumStatement) (hheat : TorusHeatTraceStatement)
    (ha : ∀ N L, PhysicalHeatAssemblyStatementV2 (H := TorusL2 N L) (ι := Direction N)) :
    TorusHeatOperatorStatement := torusHeatOperator hcore hspec hheat ha

theorem containerHeatOperatorFromV2 (hcore : ContainerClosedFormsStatement)
    (hspec : ContainerMinmaxSpectrumStatement) (hheat : ContainerHeatTraceStatement)
    (ha : ∀ N, PhysicalHeatAssemblyStatementV2 (H := ContainerL2 N) (ι := Direction N)) :
    ContainerHeatOperatorStatement := containerHeatOperator hcore hspec hheat ha

theorem torusGibbsFromV2 (hspec : TorusMinmaxSpectrumStatement) (hheat : TorusHeatTraceStatement)
    (ha : ∀ N L, GibbsStateAssemblyStatementV2 (H := TorusL2 N L) (ι := Direction N)) :
    TorusGibbsStatement := torusGibbs hspec hheat ha

theorem containerGibbsFromV2 (hspec : ContainerMinmaxSpectrumStatement)
    (hheat : ContainerHeatTraceStatement)
    (ha : ∀ N, GibbsStateAssemblyStatementV2 (H := ContainerL2 N) (ι := Direction N)) :
    ContainerGibbsStatement := containerGibbs hspec hheat ha

end SFLean.Full.Fix2.OP
