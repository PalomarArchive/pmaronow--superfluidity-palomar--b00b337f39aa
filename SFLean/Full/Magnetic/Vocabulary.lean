module

public import SFLean.Full.Defs.Operators.Gibbs
public import SFLean.Full.Defs.Paths.Observables
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-! Concrete labeled open-set forms and continuously killed magnetic paths.
The selections below have total defaults; their specification is an explicit node.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

abbrev R3 := Paths.R3
abbrev Length := Paths.Length
abbrev Duration := Paths.Duration

def interiorCube (N : ℕ) (M : Length) : Set (Paths.Start N) :=
  {X | ∀ i c, X i c ∈ Ioo 0 M.val}

def cell (N : ℕ) (M : Length) : Set (Paths.Configuration N M) :=
  Paths.projectConfiguration N M '' interiorCube N M

structure Problem where
  N : ℕ
  M : Length
  domain : Set (Paths.Configuration N M)
  center : R3
  field : R3
  potential : Paths.Configuration N M → ℝ
  bound : ℝ
  radius : ℝ

abbrev State (p : Problem) := Paths.Configuration p.N p.M
abbrev Path (p : Problem) := Paths.ConfigurationPath p.N p.M
abbrev Hilbert (p : Problem) := Operators.TorusL2 p.N p.M
abbrev Jet (p : Problem) := Operators.TorusJet p.N p.M

def Valid (p : Problem) : Prop :=
  1 ≤ p.N ∧ IsOpen p.domain ∧ closure p.domain ⊆ cell p.N p.M ∧
  Measurable p.potential ∧ 0 ≤ p.bound ∧ (∀ X, |p.potential X| ≤ p.bound) ∧
  0 < p.radius ∧ ∀ X ∈ p.domain, ∀ i,
    ‖Paths.representative p.N p.M X i - p.center‖ ≤ p.radius

def Regular (p : Problem) : Prop := Valid p ∧ Continuous p.potential

def survival (p : Problem) : Set (Path p) := {x | ∀ s, x s ∈ p.domain}

def chartPath (p : Problem) (x : Path p) : Paths.ContainerPath p.N := by
  classical
  let f := fun s => Paths.representative p.N p.M (x s)
  exact if h : Continuous f then ⟨f, h⟩ else 0

def pathArea (p : Problem) (x : Path p) : R3 :=
  ∑ i, Paths.singleArea p.center (Paths.containerParticlePath p.N (chartPath p x) i)

def clampTime (s : ℝ) : Paths.Time :=
  ⟨min 1 (max 0 s), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

def timeLaw : Measure Paths.Time :=
  (Operators.realLebesgue.restrict (Icc 0 1)).map clampTime

def potentialIntegral (p : Problem) (t : ℝ) (x : Path p) : ℝ :=
  t * ∫ s, p.potential (x s) ∂timeLaw

def multiplier (p : Problem) (t : ℝ) (x : Path p) : ℂ := by
  classical
  exact (survival p).indicator (fun x => Complex.exp
    (-Complex.I * (inner ℝ p.field (pathArea p x) : ℂ) -
      (potentialIntegral p t x : ℂ))) x

def coordinateWiener (N : ℕ) : Measure (Paths.Direction N → C(Paths.Time, ℝ)) :=
  Measure.pi (fun _ => Paths.wiener)

def trajectory (p : Problem) (t : ℝ)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) (X : State p) : Path p :=
  ⟨fun s i c => X i c + ((Real.sqrt (2*t) * w (i,c) s : ℝ) : AddCircle p.M.val),
    by fun_prop⟩

def freeLaw (p : Problem) (t : ℝ) : Measure (Path p) :=
  ((coordinateWiener p.N).prod (Operators.torusLaw p.N p.M)).map
    (fun z => trajectory p t z.1 z.2)

def pathPairing (p : Problem) (t : ℝ) (f g : Hilbert p) (x : Path p) : ℂ :=
  star (f (x Paths.zeroTime)) * multiplier p t x * g (x Paths.oneTime)

def HasPathPairing (p : Problem) (t : ℝ) (A : Hilbert p →L[ℂ] Hilbert p) : Prop :=
  ∀ f g, Integrable (pathPairing p t f g) (freeLaw p t) ∧
    inner ℂ f (A g) = ∫ x, pathPairing p t f g x ∂freeLaw p t

def TransitionSpec (p : Problem) (t : ℝ) (A : Hilbert p →L[ℂ] Hilbert p) : Prop :=
  HasPathPairing p t A ∧ ‖A‖ ≤ Real.exp (p.bound * t)

def transition (p : Problem) (t : ℝ) : Hilbert p →L[ℂ] Hilbert p :=
  Classical.epsilon (TransitionSpec p (max 0 t))

def smoothJets (p : Problem) : Set (Jet p) :=
  {u | ∃ f : State p → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift p.N => f (Operators.project p.N p.M Y)) ∧
    HasCompactSupport f ∧ tsupport f ⊆ p.domain ∧
    ∃ hf : MemLp f 2 (Operators.torusLaw p.N p.M),
    ∃ hg : ∀ d, MemLp (Operators.torusDerivative p.N p.M f d) 2
      (Operators.torusLaw p.N p.M),
      u = Operators.makeJet (hf.toLp f)
        (fun d => (hg d).toLp (Operators.torusDerivative p.N p.M f d))}

def formDomain (p : Problem) : Set (Jet p) := closure (smoothJets p)

def coefficient (p : Problem) (X : State p) (d : Paths.Direction p.N) : ℝ :=
  (1/2 : ℝ) * Paths.cross3 p.field
    (Paths.representative p.N p.M X d.1 - p.center) d.2

def magneticIntegrand (p : Problem) (v u : Jet p) (X : State p) : ℂ :=
  (∑ d : Paths.Direction p.N,
    star (-Complex.I * Operators.gradient v d X -
      (coefficient p X d : ℂ) * Operators.scalar v X) *
      (-Complex.I * Operators.gradient u d X -
        (coefficient p X d : ℂ) * Operators.scalar u X)) +
    (p.potential X : ℂ) * star (Operators.scalar v X) * Operators.scalar u X

def magneticPair (p : Problem) (v u : Jet p) : ℂ :=
  ∫ X, magneticIntegrand p v u X ∂Operators.torusLaw p.N p.M

def shift (p : Problem) : ℝ :=
  p.bound + (p.N : ℝ) * ‖p.field‖ ^ 2 * p.radius ^ 2 / 4

def shiftedPair (p : Problem) (v u : Jet p) : ℂ :=
  magneticPair p v u + ((shift p + 1 : ℝ) : ℂ) *
    inner ℂ (Operators.scalar v) (Operators.scalar u)

def Resolves (p : Problem) (R : Hilbert p →L[ℂ] Hilbert p) : Prop :=
  ∀ f, ∃ u ∈ formDomain p, Operators.scalar u = R f ∧
    ∀ v ∈ formDomain p, shiftedPair p v u = inner ℂ (Operators.scalar v) f

def ResolventSpec (p : Problem) (R : Hilbert p →L[ℂ] Hilbert p) : Prop :=
  R.IsPositive ∧ ‖R‖ ≤ 1 ∧ Resolves p R

def resolvent (p : Problem) : Hilbert p →L[ℂ] Hilbert p :=
  Classical.epsilon (ResolventSpec p)

def shiftedTransition (p : Problem) (t : ℝ) : Hilbert p →L[ℂ] Hilbert p :=
  (Real.exp (-shift p * max 0 t) : ℂ) • transition p t

def laplace (p : Problem) (f : Hilbert p) : Hilbert p :=
  ∫ t in Ioi 0, Real.exp (-t) • shiftedTransition p (max 0 t) f
    ∂Operators.realLebesgue

def heatScalar (t r : ℝ) : ℝ := Real.exp t * expNegInvGlue (r / t)

def realCfc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : ℝ → ℝ) (R : H →L[ℂ] H) : H →L[ℂ] H :=
  letI := Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)
  cfc (p := IsSelfAdjoint) f R

def formHeat (p : Problem) (t : ℝ) : Hilbert p →L[ℂ] Hilbert p :=
  (Real.exp (shift p * t) : ℂ) •
    realCfc (heatScalar t) (resolvent p)

def FeynmanKacAt (p : Problem) : Prop :=
  ∀ t : ℝ, 0 < t → transition p t = formHeat p t

def bridgeMultiplier (p : Problem) (β : Duration) (x : Paths.ContainerPath p.N) : ℂ := by
  classical
  exact {x : Paths.ContainerPath p.N | ∀ s,
    Paths.projectConfiguration p.N p.M (x s) ∈ p.domain}.indicator (fun x =>
      Complex.exp (-Complex.I * (inner ℝ p.field (Paths.area p.N p.center
        (⟨Equiv.refl _, (Equiv.refl _).bijective⟩, x)) : ℂ) -
        ((β.val * ∫ s, p.potential
          (Paths.projectConfiguration p.N p.M (x s)) ∂timeLaw : ℝ) : ℂ))) x

def kernel (p : Problem) (β : Duration) (X Y : State p) : ℂ :=
  ∫ x, bridgeMultiplier p β x ∂Paths.euclideanBridge p.N β
    (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)

def symKernel (p : Problem) (β : Duration) (X Y : State p) : ℂ :=
  (p.N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin p.N),
    kernel p β X (fun i => Y (σ i))

def PermutationInvariant (p : Problem) : Prop :=
  (∀ σ : Equiv.Perm (Fin p.N), ∀ X, X ∈ p.domain ↔ (fun i => X (σ i)) ∈ p.domain) ∧
  ∀ σ : Equiv.Perm (Fin p.N), ∀ᵐ X ∂Operators.torusLaw p.N p.M,
    p.potential (fun i => X (σ i)) = p.potential X

end SFLean.Full.Magnetic
