module

public import SFLean.Full.Fix2.MAG.Vocabulary

@[expose] public section

/-! Corrected N19 transport nodes, with a physical single-cell witness. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.MAG
open SFLean.Full.Defs SFLean.Full.Magnetic

def N19EmbeddingStatementV2 : Prop :=
  ∀ g, ValidGas g → ∀ center field (mode : Bool),
    ∃ M offset b R, Valid (embeddedProblem g M offset center field mode b R) ∧
      ContainerCellEmbedding g M offset ∧
      PermutationInvariant (embeddedProblem g M offset center field mode b R) ∧
      (embeddedProblem g M offset center field mode b R).domain.Nonempty

def N19ContainerTestsStatementV2 : Prop :=
  R01CellStatement → R02NamedLawsStatement → R0Statement →
  ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ContainerCellEmbedding g M offset →
    ∃ E F, ContainerChartMaps g p offset rfl E F ∧
      containerJetTransport g p rfl E ''
        Operators.containerSmoothJets g.N (container g) g.exclusion = symSmoothJets p

def N19ContainerClosureStatementV2 : Prop :=
  ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ContainerCellEmbedding g M offset →
    ∀ E F, ContainerChartMaps g p offset rfl E F →
    containerJetTransport g p rfl E ''
      Operators.containerSmoothJets g.N (container g) g.exclusion = symSmoothJets p →
    containerJetTransport g p rfl E '' gasDomain g = symFormDomain p

def N19ContainerPairStatementV2 : Prop :=
  N20AngularIntegrabilityStatement → N20CompletionStatement →
  ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ContainerCellEmbedding g M offset →
    ∀ E F, ContainerChartMaps g p offset rfl E F →
    containerJetTransport g p rfl E '' gasDomain g = symFormDomain p →
    ∀ u ∈ gasDomain g,
      (magneticPair p (containerJetTransport g p rfl E u)
        (containerJetTransport g p rfl E u)).re =
      if mode then rotatingVectorEnergy center field u else containerMagneticEnergy center field u

def N19ContainerMinmaxStatementV2 : Prop :=
  N19ContainerTestsStatementV2 → N19ContainerClosureStatementV2 → N19ContainerPairStatementV2 →
  R01CellStatement → R02NamedLawsStatement → R0Statement →
  N20AngularIntegrabilityStatement → N20CompletionStatement →
  ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ContainerCellEmbedding g M offset → symHeatSum p (beta g).val =
      if mode then rotatingPartition g center field else magneticPartition g center field

def N19ContainerKernelStatementV2 : Prop :=
  R01CellStatement → R05ContinuousKillingStatement → N1AlgebraStatement →
  N5BridgeAdditivityStatement → ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ContainerCellEmbedding g M offset → ∀ (t : Duration) X Y,
      X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape →
      Y ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape →
      kernel p t (physicalProjection g M offset X) (physicalProjection g M offset Y) =
        containerKernel g center field mode t X Y

def N19ContainerNamedLawsStatementV2 : Prop :=
  R02NamedLawsStatement → ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ContainerCellEmbedding g M offset →
    ((Paths.configurationLebesgue g.N).restrict
      (Paths.containerAllowed g.N g.L g.exclusion g.shape)).map
        (physicalProjection g M offset) = (Operators.torusLaw p.N p.M).restrict p.domain

def N19ContainerDiagonalStatementV2 : Prop :=
  N19ContainerKernelStatementV2 → N19ContainerNamedLawsStatementV2 →
  R01CellStatement → R02NamedLawsStatement → R05ContinuousKillingStatement →
  N1AlgebraStatement → N5BridgeAdditivityStatement →
  ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ContainerCellEmbedding g M offset →
    IntegrableOn (fun X => symKernel p (beta g) X X) p.domain (Operators.torusLaw p.N p.M) →
    IntegrableOn (fun X => containerSymKernel g center field mode (beta g) X X)
      (Paths.containerAllowed g.N g.L g.exclusion g.shape) (Paths.configurationLebesgue g.N) ∧
    (∫ X in p.domain, symKernel p (beta g) X X ∂Operators.torusLaw p.N p.M) =
      containerDiagonal g center field mode

end SFLean.Full.Fix2.MAG
