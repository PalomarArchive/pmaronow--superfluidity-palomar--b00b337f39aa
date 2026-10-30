module

public import SFLean.Full.Magnetic.CompletionNodes

@[expose] public section

/-! N19/R0 container transport: translated tests, closure, forms, then spectra. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def ContainerChartMaps (g : Gas) (p : Problem) (offset : R3) (hN : p.N = g.N)
    (E : Operators.ContainerL2 g.N →L[ℂ] Hilbert p)
    (F : Hilbert p →L[ℂ] Operators.ContainerL2 g.N) : Prop :=
  (∀ f, Supported (Operators.ambientLaw g.N)
      (Operators.containerAllowed g.N (container g) g.exclusion) f →
    ‖E f‖ = ‖f‖ ∧ F (E f) = f) ∧
  (∀ f, ∀ᵐ X ∂Operators.torusLaw p.N p.M,
    X ∈ p.domain → E f X = f (startAmbient
      (fun i => Paths.representative p.N p.M X (Fin.cast hN.symm i) - offset))) ∧
  ∀ f, ∀ᵐ X ∂Operators.torusLaw p.N p.M, X ∉ p.domain → E f X = 0

def containerJetTransport (g : Gas) (p : Problem) (hN : p.N = g.N)
    (E : Operators.ContainerL2 g.N →L[ℂ] Hilbert p) (u : Operators.ContainerJet g.N) : Jet p :=
  Operators.makeJet (E (Operators.scalar u))
    (fun d => E (Operators.gradient u (Fin.cast hN d.1, d.2)))

def N19EmbeddingStatement : Prop :=
  ∀ g, ValidGas g → ∀ center field (mode : Bool),
    ∃ M offset b R, Valid (embeddedProblem g M offset center field mode b R) ∧
      PermutationInvariant (embeddedProblem g M offset center field mode b R) ∧
      (embeddedProblem g M offset center field mode b R).domain.Nonempty

def N19ContainerTestsStatement : Prop :=
  R01CellStatement → R02NamedLawsStatement → R0Statement →
  ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ∃ E F, ContainerChartMaps g p offset rfl E F ∧
      containerJetTransport g p rfl E ''
        Operators.containerSmoothJets g.N (container g) g.exclusion = symSmoothJets p

def N19ContainerClosureStatement : Prop :=
  N19ContainerTestsStatement → R01CellStatement → R02NamedLawsStatement → R0Statement →
  ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ∀ E F, ContainerChartMaps g p offset rfl E F →
    containerJetTransport g p rfl E ''
      Operators.containerSmoothJets g.N (container g) g.exclusion = symSmoothJets p →
    containerJetTransport g p rfl E '' gasDomain g = symFormDomain p

def N19ContainerPairStatement : Prop :=
  N20AngularIntegrabilityStatement → N20CompletionStatement →
  ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ∀ E F, ContainerChartMaps g p offset rfl E F →
    containerJetTransport g p rfl E '' gasDomain g = symFormDomain p →
    ∀ u ∈ gasDomain g,
      (magneticPair p (containerJetTransport g p rfl E u)
        (containerJetTransport g p rfl E u)).re =
      if mode then rotatingVectorEnergy center field u else containerMagneticEnergy center field u

def N19ContainerMinmaxStatement : Prop :=
  N19ContainerTestsStatement → N19ContainerClosureStatement → N19ContainerPairStatement →
  R01CellStatement → R02NamedLawsStatement → R0Statement →
  N20AngularIntegrabilityStatement → N20CompletionStatement →
  ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → symHeatSum p (beta g).val =
      if mode then rotatingPartition g center field else magneticPartition g center field

def N19ContainerKernelStatement : Prop :=
  R01CellStatement → R05ContinuousKillingStatement → N1AlgebraStatement →
  N5BridgeAdditivityStatement → ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → ∀ (t : Duration) X Y,
      X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape →
      Y ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape →
      kernel p t (Paths.projectConfiguration g.N M (fun i => X i + offset))
        (Paths.projectConfiguration g.N M (fun i => Y i + offset)) =
          containerKernel g center field mode t X Y

def N19ContainerDiagonalStatement : Prop :=
  N19ContainerKernelStatement → R01CellStatement → R02NamedLawsStatement →
  R05ContinuousKillingStatement → N1AlgebraStatement → N5BridgeAdditivityStatement →
  ∀ g, ValidGas g → ∀ M offset center field mode b R,
    let p := embeddedProblem g M offset center field mode b R
    Valid p → IntegrableOn (fun X => containerSymKernel g center field mode (beta g) X X)
      (Paths.containerAllowed g.N g.L g.exclusion g.shape) (Paths.configurationLebesgue g.N) ∧
    (∫ X in p.domain, symKernel p (beta g) X X ∂Operators.torusLaw p.N p.M) =
      containerDiagonal g center field mode

def ContainerTraceStatement : Prop :=
  ∀ g, ValidGas g → ∀ center field (mode : Bool),
    let z := if mode then rotatingPartition g center field else magneticPartition g center field
    PositivePartition z ∧ (z.toReal : ℂ) = containerDiagonal g center field mode

end SFLean.Full.Magnetic
