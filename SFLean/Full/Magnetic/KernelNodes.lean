module

public import SFLean.Full.Magnetic.PotentialNodes

@[expose] public section

/-! N16--N19: pointwise bridges, convolution, and positive Hilbert-space traces. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def positiveTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → H) (_ : Orthonormal ℂ v),
    ∑ i, ENNReal.ofReal (inner ℂ (v i) (A (v i))).re

def hsSquared {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → H) (_ : Orthonormal ℂ v), ∑ i, ENNReal.ofReal (‖A (v i)‖^2)

def symSmoothJets (p : Problem) : Set (Jet p) :=
  {u | ∃ f : State p → ℂ, Test p f ∧
    (∀ (σ : Equiv.Perm (Fin p.N)) X, f (fun i => X (σ i)) = f X) ∧
    MemLp f 2 (Operators.torusLaw p.N p.M) ∧
    (∀ d, MemLp (Operators.torusDerivative p.N p.M f d) 2 (Operators.torusLaw p.N p.M)) ∧
    u = testJet p f}

def symFormDomain (p : Problem) : Set (Jet p) := closure (symSmoothJets p)

def symKernelSpec (p : Problem) (β : Duration) (A : Hilbert p →L[ℂ] Hilbert p) : Prop :=
  ∀ f, (∀ᵐ X ∂Operators.torusLaw p.N p.M,
    IntegrableOn (fun Y => symKernel p β X Y * f Y) p.domain (Operators.torusLaw p.N p.M)) ∧
    (∀ᵐ X ∂Operators.torusLaw p.N p.M,
      A f X = ∫ Y in p.domain, symKernel p β X Y * f Y ∂Operators.torusLaw p.N p.M)

def boseTransition (p : Problem) (β : Duration) : Hilbert p →L[ℂ] Hilbert p :=
  Classical.epsilon (symKernelSpec p β)

def symHeatSum (p : Problem) (t : ℝ) : ℝ≥0∞ :=
  Operators.heatSum Operators.scalar (symFormDomain p) (fun u => (magneticPair p u u).re) t

def N16KernelBoundStatement : Prop :=
  N1BorelStatement → R01CellStatement → ∀ p, Valid p → ∀ β : Duration,
    Measurable (fun z : State p × State p => kernel p β z.1 z.2) ∧
    ∀ X Y, X ∈ p.domain → Y ∈ p.domain →
      Integrable (bridgeMultiplier p β) (Paths.euclideanBridge p.N β
        (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)) ∧
      ‖kernel p β X Y‖ ≤ Real.exp (β.val*p.bound) *
        Real.rpow (4*Real.pi*β.val) (-(3*(p.N : ℝ))/2)

def N16DisintegrationStatement : Prop :=
  N8ConstructionStatement → R02NamedLawsStatement → R05ContinuousKillingStatement →
  R01CellStatement → ∀ p, Valid p → ∀ (β : Duration) (f : Hilbert p),
    ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      IntegrableOn (fun Y => kernel p β X Y * f Y) p.domain (Operators.torusLaw p.N p.M) ∧
      transition p β.val f X = ∫ Y in p.domain, kernel p β X Y * f Y
        ∂Operators.torusLaw p.N p.M

def N17BridgeConvolutionStatement : Prop :=
  N5BridgeAdditivityStatement → N16KernelBoundStatement → N1BorelStatement → R01CellStatement →
  ∀ p, Valid p → ∀ (s t : Duration) X Y, X ∈ p.domain → Y ∈ p.domain →
    IntegrableOn (fun Z => kernel p s X Z * kernel p t Z Y) p.domain
      (Operators.torusLaw p.N p.M) ∧
    kernel p ⟨s.val+t.val, add_pos s.property t.property⟩ X Y =
      ∫ Z in p.domain, kernel p s X Z * kernel p t Z Y ∂Operators.torusLaw p.N p.M

def N17HermitianStatement : Prop :=
  N5ReversalStatement → ∀ p, Valid p → ∀ (β : Duration) X Y,
    X ∈ p.domain → Y ∈ p.domain → kernel p β Y X = star (kernel p β X Y)

def N17PermutationStatement : Prop :=
  ∀ p, Valid p → PermutationInvariant p → ∀ (β : Duration)
    (σ : Equiv.Perm (Fin p.N)) X Y, X ∈ p.domain → Y ∈ p.domain →
    kernel p β (fun i => X (σ i)) (fun i => Y (σ i)) = kernel p β X Y

def N17SymmetricConvolutionStatement : Prop :=
  N17BridgeConvolutionStatement → N17HermitianStatement → N17PermutationStatement →
  N5BridgeAdditivityStatement → N5ReversalStatement → N16KernelBoundStatement →
  N1BorelStatement → R01CellStatement → ∀ p, Valid p → PermutationInvariant p →
  ∀ (s t : Duration) X Y, X ∈ p.domain → Y ∈ p.domain →
    IntegrableOn (fun Z => symKernel p s X Z * symKernel p t Z Y) p.domain
      (Operators.torusLaw p.N p.M) ∧
    symKernel p ⟨s.val+t.val, add_pos s.property t.property⟩ X Y =
      ∫ Z in p.domain, symKernel p s X Z * symKernel p t Z Y ∂Operators.torusLaw p.N p.M

def N18SymmetricOperatorStatement : Prop :=
  N16DisintegrationStatement → N11PermutationStatement → N8ConstructionStatement →
  R02NamedLawsStatement → R05ContinuousKillingStatement → R01CellStatement →
  ∀ p, Valid p → PermutationInvariant p → ∀ β,
    symKernelSpec p β (boseTransition p β)

def N18KernelL2Statement : Prop :=
  N16KernelBoundStatement → N1BorelStatement → R01CellStatement →
  ∀ p, Valid p → ∀ β, MemLp (fun z : State p × State p => symKernel p β z.1 z.2) 2
    (((Operators.torusLaw p.N p.M).restrict p.domain).prod
      ((Operators.torusLaw p.N p.M).restrict p.domain))

def N18HilbertSchmidtStatement : Prop :=
  N18KernelL2Statement →
  ∀ p, Valid p → PermutationInvariant p → ∀ β,
    symKernelSpec p β (boseTransition p β) →
    hsSquared (boseTransition p β) =
      ∫⁻ X in p.domain, ∫⁻ Y in p.domain, ENNReal.ofReal (‖symKernel p β X Y‖^2)
        ∂Operators.torusLaw p.N p.M ∂Operators.torusLaw p.N p.M

def N18TraceFactorizationStatement : Prop :=
  ∀ p, Valid p → PermutationInvariant p → ∀ β : Duration,
    (∀ t, symKernelSpec p t (boseTransition p t)) →
    positiveTrace (boseTransition p β) =
      hsSquared (boseTransition p ⟨β.val/2, half_pos β.property⟩)

def N18DiagonalStatement : Prop :=
  N17SymmetricConvolutionStatement → N17HermitianStatement → N17PermutationStatement →
  N5BridgeAdditivityStatement → N5ReversalStatement → N16KernelBoundStatement →
  N1BorelStatement → R01CellStatement → N18KernelL2Statement → N18HilbertSchmidtStatement →
  N18TraceFactorizationStatement →
  ∀ p, Valid p → PermutationInvariant p → ∀ β : Duration,
    (∀ t, symKernelSpec p t (boseTransition p t)) →
    IntegrableOn (fun X => symKernel p β X X) p.domain (Operators.torusLaw p.N p.M) ∧
    0 ≤ (∫ X in p.domain, symKernel p β X X ∂Operators.torusLaw p.N p.M).re ∧
    (∫ X in p.domain, symKernel p β X X ∂Operators.torusLaw p.N p.M).im = 0 ∧
    positiveTrace (boseTransition p β) =
      ENNReal.ofReal ((∫ X in p.domain, symKernel p β X X ∂Operators.torusLaw p.N p.M).re)

def N19EigenfamilyStatement : Prop :=
  ∀ p, Valid p → p.domain.Nonempty → PermutationInvariant p →
    ∃ u, Operators.IsMinmaxEigenfamily (symFormDomain p)
      (fun v => (magneticPair p v v).re) (magneticPair p) u

def N19SpectralOperatorStatement : Prop :=
  MagneticFKStatement → N19EigenfamilyStatement →
  ∀ p, Valid p → p.domain.Nonempty → PermutationInvariant p → ∀ β,
    symKernelSpec p β (boseTransition p β) →
    boseTransition p β = Operators.heatOperator (symFormDomain p)
      (fun u => (magneticPair p u u).re) (magneticPair p) β.val

def N19SpectralTraceStatement : Prop :=
  N19EigenfamilyStatement → N19SpectralOperatorStatement → MagneticFKStatement →
  ∀ p, Valid p → p.domain.Nonempty → PermutationInvariant p → ∀ β,
    symKernelSpec p β (boseTransition p β) →
    symHeatSum p β.val ≠ 0 ∧ symHeatSum p β.val ≠ ⊤ ∧
    positiveTrace (boseTransition p β) = symHeatSum p β.val

end SFLean.Full.Magnetic
