module

public import SFLean.Full.Magnetic.GraphNodes

@[expose] public section

/-! N14: sesquilinear estimates and Hilbert representation are separate leaves. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def WeakSolution (p : Problem) (f : Hilbert p) (u : Jet p) : Prop :=
  u ∈ formDomain p ∧ ∀ v ∈ formDomain p,
    shiftedPair p v u = inner ℂ (Operators.scalar v) f

def N14IntegrabilityStatement : Prop :=
  ∀ p, Valid p → ∀ v ∈ formDomain p, ∀ u ∈ formDomain p,
    Integrable (magneticIntegrand p v u) (Operators.torusLaw p.N p.M)

def N14SesquilinearStatement : Prop :=
  N14IntegrabilityStatement → ∀ p, Valid p →
    (∀ u ∈ formDomain p, ∀ v ∈ formDomain p,
      shiftedPair p v u = star (shiftedPair p u v)) ∧
    ∀ v ∈ formDomain p, ∀ u ∈ formDomain p, ∀ w ∈ formDomain p, ∀ a b : ℂ,
      shiftedPair p v (a • u + b • w) = a*shiftedPair p v u + b*shiftedPair p v w

def N14CoercivityStatement : Prop :=
  N14IntegrabilityStatement → ∀ p, Valid p → ∃ C : ℝ, 0 < C ∧
    (∀ u ∈ formDomain p,
      (1/2 : ℝ) * Operators.kinetic u + ‖Operators.scalar u‖^2 ≤ (shiftedPair p u u).re) ∧
    ∀ v ∈ formDomain p, ∀ u ∈ formDomain p,
      ‖shiftedPair p v u‖ ≤ C * ‖v‖ * ‖u‖

def N14RieszSolveStatement : Prop :=
  ∀ p, Valid p → ∀ f, ∃! u, WeakSolution p f u

def N14RepresentationStatement : Prop :=
  R09LinearGraphStatement → N14IntegrabilityStatement → N14SesquilinearStatement →
  N14CoercivityStatement → N14RieszSolveStatement

def N14ResolventBuildStatement : Prop :=
  N14RieszSolveStatement → N14IntegrabilityStatement → N14SesquilinearStatement →
  N14CoercivityStatement → ∀ p, Valid p → ∃ R, ResolventSpec p R

def N14ResolventStatement : Prop :=
  ∀ p, Valid p → ResolventSpec p (resolvent p)

def N14TestPairingStatement : Prop :=
  N14IntegrabilityStatement → ∀ p, Regular p → ∀ f, Test p f →
    ∀ u ∈ formDomain p,
      shiftedPair p (testJet p f) u = inner ℂ
        (toL2 (Operators.torusLaw p.N p.M) (testHamiltonian p f) +
          ((shift p + 1 : ℝ) : ℂ) • Operators.scalar (testJet p f)) (Operators.scalar u)

def N15LaplaceTestEquationStatement : Prop :=
  N12GeneratorStatement → (∀ p, Valid p → SemigroupPackage p) →
  ∀ p, Regular p → ∀ g, Test p g → ∀ f,
    inner ℂ (toL2 (Operators.torusLaw p.N p.M) (testHamiltonian p g) +
      ((shift p + 1 : ℝ) : ℂ) • Operators.scalar (testJet p g)) (laplace p f) =
        inner ℂ (Operators.scalar (testJet p g)) f

def N15WeakLaplaceStatement : Prop :=
  ∀ p, Regular p → ∀ f, ∃ u, WeakSolution p f u ∧ Operators.scalar u = laplace p f

def N15TestDensityStatement : Prop :=
  N13GraphStatement → N14IntegrabilityStatement → N14CoercivityStatement →
  N14TestPairingStatement → N15LaplaceTestEquationStatement → N12GeneratorStatement →
  (∀ p, Valid p → SemigroupPackage p) → N15WeakLaplaceStatement

def N15ResolventIdentityStatement : Prop :=
  ∀ p, Regular p → ∀ f, laplace p f = resolvent p f

theorem selectedResolvent (h : ∀ p, Valid p → ∃ R, ResolventSpec p R) :
    N14ResolventStatement := by
  intro p hp
  exact Classical.epsilon_spec (h p hp)

theorem identifyResolvent (hsolve : N14RieszSolveStatement)
    (hres : N14ResolventStatement) (hweak : N15WeakLaplaceStatement) :
    N15ResolventIdentityStatement := by
  intro p hp f
  obtain ⟨u, hu, he⟩ := hweak p hp f
  obtain ⟨v, hv, hscalar, hpair⟩ := (hres p hp.1).2.2 f
  obtain ⟨w, hw, huniq⟩ := hsolve p hp.1 f
  have huv : u = v := (huniq u hu).trans (huniq v ⟨hv, hpair⟩).symm
  exact he.symm.trans ((congrArg Operators.scalar huv).trans hscalar)

end SFLean.Full.Magnetic
