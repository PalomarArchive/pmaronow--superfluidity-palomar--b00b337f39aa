module

public import SFLean.Full.Defs.Operators.Geometry
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

/-! Symmetric smooth tests closed in the Hilbert form norm, and weak operator graphs. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

abbrev FormJet (H : Type*) (ι : Type*) := PiLp 2 (fun _ : Option ι => H)

section Jet
variable {H ι : Type*}

def scalar (u : FormJet H ι) : H := u.ofLp none

def gradient (u : FormJet H ι) (p : ι) : H := u.ofLp (some p)

def makeJet (f : H) (g : ι → H) : FormJet H ι :=
  WithLp.toLp 2 (fun p => p.elim f g)
end Jet

abbrev TorusJet (N : ℕ) (L : Length) := FormJet (TorusL2 N L) (Direction N)
abbrev ContainerJet (N : ℕ) := FormJet (ContainerL2 N) (Direction N)

def torusDerivative (N : ℕ) (L : Length) (f : Configuration N L → ℂ)
    (p : Direction N) (X : Configuration N L) : ℂ :=
  fderiv ℝ (fun Y : Lift N => f (project N L Y)) (representative N L X)
    (Pi.single p.1 (Pi.single p.2 1))

def ambientDerivative (N : ℕ) (f : Ambient N → ℂ) (p : Direction N)
    (X : Ambient N) : ℂ := fderiv ℝ f X (EuclideanSpace.basisFun (Direction N) ℝ p)

def torusSmoothJets (N : ℕ) (L : Length) (a : ℝ) : Set (TorusJet N L) :=
  {u | ∃ f : Configuration N L → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lift N => f (project N L Y)) ∧
    HasCompactSupport f ∧ tsupport f ⊆ torusAllowed N L a ∧
    (∀ (σ : Equiv.Perm (Fin N)) X, f (torusPermute σ X) = f X) ∧
    ∃ hf : MemLp f 2 (torusLaw N L),
    ∃ hg : ∀ p, MemLp (torusDerivative N L f p) 2 (torusLaw N L),
      u = makeJet (hf.toLp f) (fun p => (hg p).toLp (torusDerivative N L f p))}

def containerSmoothJets (N : ℕ) (U : Set R3) (a : ℝ) : Set (ContainerJet N) :=
  {u | ∃ f : Ambient N → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
    tsupport f ⊆ containerAllowed N U a ∧
    (∀ (σ : Equiv.Perm (Fin N)) X, f (ambientPermute σ X) = f X) ∧
    ∃ hf : MemLp f 2 (ambientLaw N),
    ∃ hg : ∀ p, MemLp (ambientDerivative N f p) 2 (ambientLaw N),
      u = makeJet (hf.toLp f) (fun p => (hg p).toLp (ambientDerivative N f p))}

def torusFormDomain (N : ℕ) (L : Length) (a : ℝ) : Set (TorusJet N L) :=
  closure (torusSmoothJets N L a)

def containerFormDomain (N : ℕ) (U : Set R3) (a : ℝ) : Set (ContainerJet N) :=
  closure (containerSmoothJets N U a)

section AbstractForm
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

/-- A closed Hilbert carrier; density in the supported symmetric space is a separate result. -/
abbrev physicalSpace (D : Set (FormJet H ι)) : Submodule ℂ H :=
  (Submodule.span ℂ (scalar '' D)).topologicalClosure

def kinetic (u : FormJet H ι) : ℝ := ∑ p, ‖gradient u p‖ ^ 2

def kineticPair (v u : FormJet H ι) : ℂ :=
  ∑ p, inner ℂ (gradient v p) (gradient u p)

/-- The weak equation is tested on the full form domain and both entries are physical. -/
def weakGraph (D : Set (FormJet H ι)) (q : FormJet H ι → FormJet H ι → ℂ) :
    Set (physicalSpace D × physicalSpace D) :=
  {z | ∃ u ∈ D, scalar u = (z.1 : H) ∧
    ∀ v ∈ D, q v u = inner ℂ (scalar v) (z.2 : H)}

/-- Closedness includes linearity and uniqueness of the scalar representative. -/
def IsClosedForm (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ) : Prop :=
  IsClosed D ∧ (∃ Q : Submodule ℂ (FormJet H ι), (Q : Set _) = D) ∧
  Set.InjOn scalar D ∧ ∃ c A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ u ∈ D,
    0 ≤ q u + c * ‖scalar u‖ ^ 2 ∧
    ‖u‖ ^ 2 ≤ A * (q u + c * ‖scalar u‖ ^ 2) ∧
    q u + c * ‖scalar u‖ ^ 2 ≤ B * ‖u‖ ^ 2

/-- Usual self-adjointness, with the graph fixed by the weak equation. -/
def HasSelfAdjointOperator (D : Set (FormJet H ι))
    (q : FormJet H ι → FormJet H ι → ℂ) : Prop :=
  ∃ A : physicalSpace D →ₗ.[ℂ] physicalSpace D,
    IsSelfAdjoint A ∧ (A.graph : Set _) = weakGraph D q

/-- A positive shift is allowed, in particular for rotating forms. -/
def HasCompactResolvent (D : Set (FormJet H ι))
    (q : FormJet H ι → FormJet H ι → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ R : physicalSpace D →L[ℂ] physicalSpace D,
    IsCompactOperator R ∧ ∀ f : physicalSpace D, ∃ u ∈ D,
      scalar u = (R f : H) ∧ ∀ v ∈ D,
        q v u + (c : ℂ) * inner ℂ (scalar v) (scalar u) =
          inner ℂ (scalar v) (f : H)
end AbstractForm

abbrev torusSpace (N : ℕ) (L : Length) (a : ℝ) :=
  physicalSpace (torusFormDomain N L a)
abbrev containerSpace (N : ℕ) (U : Set R3) (a : ℝ) :=
  physicalSpace (containerFormDomain N U a)

def twistedPair {N : ℕ} {L : Length} (ϑ : R3) (v u : TorusJet N L) : ℂ :=
  ∑ p : Direction N, inner ℂ
    ((-Complex.I) • gradient v p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar v)
    ((-Complex.I) • gradient u p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u)

def twisted {N : ℕ} {L : Length} (ϑ : R3) (u : TorusJet N L) : ℝ :=
  ∑ p : Direction N,
    ‖(-Complex.I) • gradient u p + ((ϑ p.2 / L.val : ℝ) : ℂ) • scalar u‖ ^ 2

def axialTwist (θ : ℝ) : R3 := WithLp.toLp 2 (fun c => if c = 0 then θ else 0)

def angularIntegrand {N : ℕ} (n center : R3) (v u : ContainerJet N)
    (X : Ambient N) : ℂ :=
  star (scalar v X) * ∑ p : Direction N,
    ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
      (-Complex.I * gradient u p X)

def angularPair {N : ℕ} (n center : R3) (v u : ContainerJet N) : ℂ := by
  classical
  exact if Integrable (angularIntegrand n center v u) (ambientLaw N)
    then ∫ X, angularIntegrand n center v u X ∂ambientLaw N else 0

def rotatingPair {N : ℕ} (n center : R3) (ω : ℝ) (v u : ContainerJet N) : ℂ :=
  kineticPair v u - (ω : ℂ) * angularPair n center v u

def rotating {N : ℕ} (n center : R3) (ω : ℝ) (u : ContainerJet N) : ℝ :=
  kinetic u - ω * (angularPair n center u u).re

def torusHamiltonianGraph (N : ℕ) (L : Length) (a : ℝ) (ϑ : R3) :=
  weakGraph (torusFormDomain N L a) (twistedPair ϑ)

def containerHamiltonianGraph (N : ℕ) (U : Set R3) (a : ℝ) :=
  weakGraph (containerFormDomain N U a) kineticPair

def rotatingHamiltonianGraph (N : ℕ) (U : Set R3) (a : ℝ) (n center : R3) (ω : ℝ) :=
  weakGraph (containerFormDomain N U a) (rotatingPair n center ω)

end SFLean.Full.Operators
