module

public import SFLean.Full.Fix2.MAG.Closure
public import SFLean.Full.Fix2.MAG.Diagonal
public import SFLean.Full.Fix2.MAG.NamedLaws
public import SFLean.Full.Fix2.MAG.Minmax

@[expose] public section

/-! The physical trace assembly carries the single-cell witness at every use. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.MAG
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem assemble_containerTraceV2
    (hcell : R01CellStatement) (hlaw : R02NamedLawsStatement) (hR0 : R0Statement)
    (hkill : R05ContinuousKillingStatement) (h1 : N1BorelStatement) (halg : N1AlgebraStatement)
    (h5 : N5BridgeAdditivityStatement) (hrev : N5ReversalStatement)
    (h8 : N8ConstructionStatement) (hperm : N11PermutationStatement)
    (hk : N16KernelBoundStatement) (hdis : N16DisintegrationStatement)
    (hck : N17SymmetricConvolutionStatement) (hherm : N17HermitianStatement)
    (hkperm : N17PermutationStatement) (hsym : N18SymmetricOperatorStatement)
    (hl2 : N18KernelL2Statement) (hhs : N18HilbertSchmidtStatement)
    (hfactor : N18TraceFactorizationStatement) (hdiag : N18DiagonalStatement)
    (heigen : N19EigenfamilyStatement) (hspec : N19SpectralOperatorStatement)
    (htrace : N19SpectralTraceStatement) (hfk : MagneticFKStatement)
    (hembed : N19EmbeddingStatementV2) (htest : N19ContainerTestsStatementV2)
    (hpair : N19ContainerPairStatementV2)
    (hkchart : N19ContainerKernelStatementV2)
    (hang : N20AngularIntegrabilityStatement) (hcomplete : N20CompletionStatement) :
    ContainerTraceStatement := by
  intro g hg center field mode
  obtain ⟨M, offset, b, R, hp, he, hpi, hne⟩ := hembed g hg center field mode
  let p := embeddedProblem g M offset center field mode b R
  have hS (t : Duration) : symKernelSpec p t (boseTransition p t) :=
    hsym hdis hperm h8 hlaw hkill hcell p hp hpi t
  obtain ⟨hz, hf, htr⟩ := htrace heigen hspec hfk p hp hne hpi (beta g) (hS _)
  obtain ⟨hi, hre, him, hdi⟩ := hdiag hck hherm hkperm h5 hrev hk h1 hcell hl2 hhs hfactor
    p hp hpi (beta g) hS
  have hlevel := containerMinmaxV2 htest containerClosureV2 hpair hcell hlaw hR0 hang hcomplete
    g hg M offset center field mode b R hp he
  obtain ⟨_, htransport⟩ := containerDiagonalV2 hkchart containerNamedLawsV2 hcell hlaw hkill halg h5
    g hg M offset center field mode b R hp he hi
  let z := if mode then rotatingPartition g center field else magneticPartition g center field
  have hpos : PositivePartition z := by
    change z ≠ 0 ∧ z ≠ ⊤
    change symHeatSum p (beta g).val = z at hlevel
    rw [← hlevel]
    exact ⟨hz, hf⟩
  refine ⟨hpos, ?_⟩
  have hsum : ENNReal.ofReal ((∫ X in p.domain, symKernel p (beta g) X X
      ∂Operators.torusLaw p.N p.M).re) = z := hdi.symm.trans (htr.trans hlevel)
  have hcomplex : (z.toReal : ℂ) = ∫ X in p.domain, symKernel p (beta g) X X
      ∂Operators.torusLaw p.N p.M := by
    apply Complex.ext
    · change z.toReal = _
      rw [← hsum, ENNReal.toReal_ofReal hre]
    · exact him.symm
  exact hcomplex.trans htransport

end SFLean.Full.Fix2.MAG
