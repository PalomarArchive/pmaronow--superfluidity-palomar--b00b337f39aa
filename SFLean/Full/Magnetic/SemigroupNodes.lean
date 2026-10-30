module

public import SFLean.Full.Magnetic.OpenSetNodes
public import SFLean.Full.Magnetic.AreaInputs

@[expose] public section

/-! N8--N11: construction and semigroup properties from concrete path laws. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def N8EndpointMarginalsStatement : Prop :=
  N2WienerStatement → ∀ p (t : ℝ), 0 ≤ t → ∀ s : Paths.Time,
    MeasurePreserving (fun x : Path p => x s) (freeLaw p t) (Operators.torusLaw p.N p.M)

def N8MultiplierStatement : Prop :=
  N1BorelStatement → R01CellStatement → ∀ p, Valid p → ∀ t : ℝ, 0 ≤ t →
    Measurable (multiplier p t) ∧
    (∀ x, ‖multiplier p t x‖ ≤ Real.exp (p.bound*t)) ∧
    ∀ x : Path p, Integrable (fun s => p.potential (x s)) timeLaw

def N8BoundedPairingStatement : Prop :=
  N8EndpointMarginalsStatement → N8MultiplierStatement →
  N2WienerStatement → N1BorelStatement → R01CellStatement →
  ∀ p, Valid p → ∀ t : ℝ, 0 ≤ t → ∃ A, TransitionSpec p t A

def N8ConstructionStatement : Prop :=
  ∀ p, Valid p → ∀ t : ℝ, 0 ≤ t → TransitionSpec p t (transition p t)

def N8SupportStatement : Prop :=
  N8ConstructionStatement → ∀ p, Valid p → ∀ t : ℝ, 0 ≤ t → ∀ f,
    Supported (Operators.torusLaw p.N p.M) p.domain (transition p t f)

def N8ZeroTimeStatement : Prop :=
  N8ConstructionStatement → N2WienerStatement → ∀ p, Valid p → ∀ f,
    (transition p 0 f : State p → ℂ) =ᵐ[Operators.torusLaw p.N p.M]
      p.domain.indicator (fun X => f X)

def N8UntwistedReductionStatement : Prop :=
  ∀ p, p.field = 0 → p.potential = 0 → ∀ t x,
    multiplier p t x = (survival p).indicator (fun _ => (1 : ℂ)) x

def N9SemigroupStatement : Prop :=
  N8ConstructionStatement → N4FreeAdditivityStatement →
  ∀ p, Valid p → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    transition p (s+t) = (transition p s).comp (transition p t)

def N10SelfAdjointStatement : Prop :=
  N8ConstructionStatement → N5ReversalStatement →
  ∀ p, Valid p → ∀ t : ℝ, IsSelfAdjoint (transition p t)

def N11ContinuityStatement : Prop :=
  N8ConstructionStatement → N7FreeMomentStatement →
  ∀ p, Valid p → ∀ f, Continuous (fun t : ℝ => shiftedTransition p (max 0 t) f)

def N11ContractionStatement : Prop :=
  N8ConstructionStatement → ∀ p, Valid p → ∀ t : ℝ, 0 ≤ t → ∀ f,
    ‖shiftedTransition p t f‖ ≤ ‖f‖

def N11ShiftedSemigroupStatement : Prop :=
  (∀ p, Valid p → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    transition p (s+t) = (transition p s).comp (transition p t)) →
  ∀ p, Valid p → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    shiftedTransition p (s+t) = (shiftedTransition p s).comp (shiftedTransition p t)

def N11ShiftedAdjointStatement : Prop :=
  (∀ p, Valid p → ∀ t : ℝ, IsSelfAdjoint (transition p t)) →
  ∀ p, Valid p → ∀ t : ℝ, IsSelfAdjoint (shiftedTransition p t)

def N11PermutationStatement : Prop :=
  N8ConstructionStatement → ∀ p, Valid p → PermutationInvariant p →
  ∀ t : ℝ, 0 ≤ t → ∀ σ : Equiv.Perm (Fin p.N), ∀ f g : Hilbert p,
    (fun X => f (fun i => X (σ i))) =ᵐ[Operators.torusLaw p.N p.M] g →
    (fun X => transition p t f (fun i => X (σ i))) =ᵐ[Operators.torusLaw p.N p.M]
      transition p t g

def SemigroupPackage (p : Problem) : Prop :=
  (∀ s t, 0 ≤ s → 0 ≤ t →
    shiftedTransition p (s+t) = (shiftedTransition p s).comp (shiftedTransition p t)) ∧
  (∀ f, Continuous (fun t : ℝ => shiftedTransition p (max 0 t) f)) ∧
  (∀ t, 0 ≤ t → ∀ f, ‖shiftedTransition p t f‖ ≤ ‖f‖) ∧
  ∀ t, IsSelfAdjoint (shiftedTransition p t)

def G1aStatement : Prop :=
  ∀ p, Valid p → p.N = 1 → p.potential = 0 →
    (∀ t : ℝ, 0 ≤ t → TransitionSpec p t (transition p t)) ∧ SemigroupPackage p

theorem selectedTransition (h : ∀ p, Valid p → ∀ t : ℝ, 0 ≤ t → ∃ A, TransitionSpec p t A) :
    N8ConstructionStatement := by
  intro p hp t ht
  simpa only [transition, max_eq_right ht] using
    Classical.epsilon_spec (h p hp t ht)

theorem pathPairing_unique (p : Problem) (t : ℝ)
    (A B : Hilbert p →L[ℂ] Hilbert p)
    (hA : HasPathPairing p t A) (hB : HasPathPairing p t B) : A = B := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  exact (hA f g).2.trans (hB f g).2.symm

theorem untwistedMultiplier : N8UntwistedReductionStatement := by
  classical
  intro p hfield hV t x
  simp [multiplier, hfield, potentialIntegral, hV]

end SFLean.Full.Magnetic
