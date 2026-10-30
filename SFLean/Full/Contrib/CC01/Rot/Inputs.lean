module

public import SFLean.Full.Magnetic.CoreAssembly
public import SFLean.Full.Fix2.OP.Magnetic
public import SFLean.Full.Fix2.MAG.TraceAssembly
public import SFLean.W.MGX011.AreaBorel
public import SFLean.W.MGX012.AreaAlgebra
public import SFLean.W.MGX013.Wiener
public import SFLean.W.MGX014.Convergence
public import SFLean.W.MGX015.FreeAdditivity
public import SFLean.W.MGX016.BridgeAdditivity
public import SFLean.W.MGX017.Reversal
public import SFLean.W.MGX019.FreeMoment
public import SFLean.W.MGX020.EndpointOrthogonality
public import SFLean.W.MGX037.Integrability
public import SFLean.W.MGX038.Sesquilinear
public import SFLean.W.MGX039.Mixed
public import SFLean.W.MGX041.Resolvent
public import SFLean.W.MGX042.TestPairing
public import SFLean.W.MGX043.LaplaceTestEquation
public import SFLean.W.MGX045.Assembly
public import SFLean.W.MGX046.ExitTail
public import SFLean.W.MGX047.PhaseRemainder
public import SFLean.W.MGX049.KillRemoval
public import SFLean.W.MGX052.PhaseMoment
public import SFLean.W.MGX053.LaplaceDefect
public import SFLean.W.MGX054.GraphLift
public import SFLean.W.MGX055.BufferedSupport
public import SFLean.W.MGX056.BufferedLimit
public import SFLean.W.MGX057.WeakClosedGraph
public import SFLean.W.MGX065.Disintegration
public import SFLean.W.MGX066.BridgeConvolution
public import SFLean.W.MGX067.Hermitian
public import SFLean.W.MGX068.Permutation
public import SFLean.W.MGX069.SymmetricConvolution
public import SFLean.W.MGX070.SymmetricOperator
public import SFLean.W.MGX076.KernelBound
public import SFLean.W.MGX077.Cell
public import SFLean.W.MGX078.ChartIsometry
public import SFLean.W.MGX078.TestTransport
public import SFLean.W.MGX079.Closure
public import SFLean.W.MGX079.Killing
public import SFLean.W.MGX080.Buffered
public import SFLean.W.MGX080.ClosedSupport
public import SFLean.W.MGX081.LinearGraph
public import SFLean.W.MGX082.PotentialApproximation
public import SFLean.W.MGX083.Occupation
public import SFLean.W.MGX084.TransitionLimit
public import SFLean.W.MGX085.ResolventLimit
public import SFLean.W.MGX086.FunctionalCalculus
public import SFLean.W.MGX103.Construction
public import SFLean.W.MGX104.ZeroTime
public import SFLean.W.MGX105.Continuity
public import SFLean.W.MGX106.Permutation
public import SFLean.W.MGX107.Energy
public import SFLean.W.MGX108.CompactEmbedding
public import SFLean.W.MGX109.InfiniteDimension
public import SFLean.W.MGX110.CompactResolution
public import SFLean.W.MGX113.ResolventEigenfamily
public import SFLean.W.MGX114.Minmax
public import SFLean.W.MGX118.EigenAction
public import SFLean.W.F2MAG003.Embedding
public import SFLean.W.F2MAG003.Coordinates

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

theorem cell : R01CellStatement := MGX077.R01CellStatement_holds
theorem laws : R02NamedLawsStatement := F2MAG003.named_laws
theorem borel : N1BorelStatement := MGX011.N1BorelStatement_holds
theorem algebra : N1AlgebraStatement := MGX012.N1AlgebraStatement_holds
theorem construction : N8ConstructionStatement := MGX103.N8ConstructionStatement_holds
theorem bridgeAdd : N5BridgeAdditivityStatement := MGX016.N5BridgeAdditivityStatement_holds
theorem reversal : N5ReversalStatement := MGX017.N5ReversalStatement_holds
theorem killing : R05ContinuousKillingStatement := MGX079.R05ContinuousKillingStatement_holds
theorem kernelBound : N16KernelBoundStatement := MGX076.N16KernelBoundStatement_holds

theorem symmetricFamily : N18SymmetricFamilyStatement :=
  MGX070.N18SymmetricOperatorStatement_holds MGX065.N16DisintegrationStatement_holds
    MGX106.N11PermutationStatement_holds construction laws killing cell

theorem chart : R0Statement :=
  assemble_R0 cell laws MGX078.R03ChartIsometryStatement_holds
    MGX078.R04TestTransportStatement_holds MGX079.R04ClosureTransportStatement_holds

theorem eigenfamily : N19EigenfamilyStatement :=
  Fix2.OP.magneticEigenfamilyFromV2 MGX107.N19ClosedSymmetricFormStatement_holds
    MGX108.N19CompactEmbeddingStatement_holds MGX109.N19InfiniteDimensionStatement_holds
    MGX110.N19CompactResolutionStatement_holds Fix2.OP.n19BasisEnumerationV2
    Fix2.OP.n19PositiveResolventV2 MGX113.N19ResolventEigenfamilyStatement_holds
    MGX114.N19MinmaxCharacterizationStatement_holds

theorem resolventSpec : N14ResolventStatement :=
  MGX045.resolvent_from_components MGX081.R09LinearGraphStatement_holds
    MGX037.N14IntegrabilityStatement_holds MGX038.N14SesquilinearStatement_holds
    MGX039.N14CoercivityStatement_holds MGX041.N14ResolventBuildStatement_holds

/-- The analytic FK reduction uses the proved phase comparison and all Borel limits. -/
theorem magneticFK_of_leaves (h9 : N9SemigroupStatement)
    (h11 : N11ContinuityStatement) (hgauss : N12GaussianTaylorStatement) : MagneticFKStatement := by
  have hsem := assemble_semigroup construction MGX015.N4FreeAdditivityStatement_holds
    reversal MGX019.N7FreeMomentStatement_holds h9 MGX105.N10SelfAdjointStatement_holds h11
  have hgen := assemble_generator algebra MGX014.N3ConvergenceStatement_holds
    MGX019.N7FreeMomentStatement_holds MGX020.N7EndpointOrthogonalityStatement_holds
    construction MGX046.N12ExitTailStatement_holds MGX047.N12PhaseRemainderStatement_holds
    hgauss MGX049.N12KillRemovalStatement_holds
  have hgraph := assemble_graph uniformHeatBound MGX052.N13PhaseReflectionStatement_holds
    MGX053.N13LaplaceDefectStatement_holds MGX054.N13FreeGraphLiftStatement_holds
    MGX055.N13BufferedSupportStatement_holds MGX056.N13BufferedLimitStatement_holds
    MGX057.N13WeakClosedGraphStatement_holds MGX019.N7FreeMomentStatement_holds construction
    MGX103.N8SupportStatement_holds hsem MGX080.R06BufferedGeometryStatement_holds
    MGX080.R07ClosedSupportStatement_holds MGX081.R09LinearGraphStatement_holds
  have hid := MGX045.resolventIdentity_from_components MGX081.R09LinearGraphStatement_holds
    MGX037.N14IntegrabilityStatement_holds MGX038.N14SesquilinearStatement_holds
    MGX039.N14CoercivityStatement_holds MGX041.N14ResolventBuildStatement_holds hgraph
    MGX042.N14TestPairingStatement_holds MGX043.N15LaplaceTestEquationStatement_holds hgen hsem
  exact assemble_boundedFK (assemble_regularFK hsem resolventSpec hid)
    MGX082.N15PotentialApproximationStatement_holds construction
    MGX083.N15OccupationConvergenceStatement_holds MGX084.N15TransitionLimitStatement_holds
    resolventSpec MGX037.N14IntegrabilityStatement_holds MGX039.N14CoercivityStatement_holds
    MGX085.N15FormResolventLimitStatement_holds MGX086.N15FunctionalCalculusLimitStatement_holds

/-- Extending the symmetric weak eigen-equation to every labelled form test. -/
def SymmetricWeakEigenStatement : Prop :=
  ∀ p, Valid p → p.domain.Nonempty → PermutationInvariant p → ∀ k,
    let u := Operators.spectralJets (symFormDomain p)
      (fun v => (magneticPair p v v).re) (magneticPair p) k
    let E := (Operators.minmax Operators.scalar (symFormDomain p)
      (fun v => (magneticPair p v v).re) k).toReal
    ∀ v ∈ formDomain p,
      magneticPair p v u = (E : ℂ) * inner ℂ (Operators.scalar v) (Operators.scalar u)

end SFLean.Full.Contrib.CC01.Rot
