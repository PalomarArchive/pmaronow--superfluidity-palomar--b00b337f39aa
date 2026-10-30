module

public import SFLean.Full.Magnetic.Vocabulary

@[expose] public section

/-! Test generators, buffered domains, and the concrete chart comparison. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def Test (p : Problem) (f : State p → ℂ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun Y : Operators.Lift p.N => f (Operators.project p.N p.M Y)) ∧
  HasCompactSupport f ∧ tsupport f ⊆ p.domain

def toL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) : Lp ℂ 2 μ := by
  classical
  exact if h : MemLp f 2 μ then h.toLp f else 0

def testJet (p : Problem) (f : State p → ℂ) : Jet p :=
  Operators.makeJet (toL2 (Operators.torusLaw p.N p.M) f)
    (fun d => toL2 (Operators.torusLaw p.N p.M) (Operators.torusDerivative p.N p.M f d))

def testHamiltonian (p : Problem) (f : State p → ℂ) (X : State p) : ℂ :=
  -(∑ d : Paths.Direction p.N,
    Operators.torusDerivative p.N p.M (Operators.torusDerivative p.N p.M f d) d X) +
    2 * Complex.I * (∑ d : Paths.Direction p.N,
      (coefficient p X d : ℂ) * Operators.torusDerivative p.N p.M f d X) +
    ((∑ d : Paths.Direction p.N, coefficient p X d ^ 2) + p.potential X : ℝ) * f X

def buffered (p : Problem) (n : ℕ) : Set (State p) :=
  {X | (1 : ℝ) / ((n : ℝ)+1) < Metric.infDist X p.domainᶜ}

def bufferedProblem (p : Problem) (n : ℕ) : Problem :=
  {p with domain := buffered p n}

def freeProblem (p : Problem) : Problem :=
  {p with domain := univ, field := 0, potential := 0, bound := 0}

def heatDefect (p : Problem) (h : ℝ) (u : Hilbert p) : ℝ :=
  ‖u‖ ^ 2 - (inner ℂ u (transition (freeProblem p) h u)).re

def magneticDefect (p : Problem) (h : ℝ) (u : Hilbert p) : ℝ :=
  ‖u‖ ^ 2 - (inner ℂ u (shiftedTransition p h u)).re

def ambientStart {N : ℕ} (X : Operators.Ambient N) : Paths.Start N :=
  fun i => Operators.position X i

def startAmbient {N : ℕ} (X : Paths.Start N) : Operators.Ambient N :=
  WithLp.toLp 2 (fun d => X d.1 d.2)

def euclideanDomain (p : Problem) : Set (Operators.Ambient p.N) :=
  {X | ambientStart X ∈ interiorCube p.N p.M ∧
    Paths.projectConfiguration p.N p.M (ambientStart X) ∈ p.domain}

def euclideanSmoothJets (N : ℕ) (G : Set (Operators.Ambient N)) : Set (Operators.ContainerJet N) :=
  {u | ∃ f : Operators.Ambient N → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ G ∧
    ∃ hf : MemLp f 2 (Operators.ambientLaw N),
    ∃ hg : ∀ d, MemLp (Operators.ambientDerivative N f d) 2 (Operators.ambientLaw N),
      u = Operators.makeJet (hf.toLp f) (fun d => (hg d).toLp (Operators.ambientDerivative N f d))}

def euclideanFormDomain (N : ℕ) (G : Set (Operators.Ambient N)) : Set (Operators.ContainerJet N) :=
  closure (euclideanSmoothJets N G)

def Supported {X : Type*} [MeasurableSpace X] (μ : Measure X) (G : Set X)
    (f : Lp ℂ 2 μ) : Prop := ∀ᵐ X ∂μ, X ∉ G → f X = 0

def ChartMaps (p : Problem)
    (E : Operators.ContainerL2 p.N →L[ℂ] Hilbert p)
    (F : Hilbert p →L[ℂ] Operators.ContainerL2 p.N) : Prop :=
  (∀ f, Supported (Operators.ambientLaw p.N) (euclideanDomain p) f →
    ‖E f‖ = ‖f‖ ∧ F (E f) = f) ∧
  (∀ g, Supported (Operators.torusLaw p.N p.M) p.domain g →
    ‖F g‖ = ‖g‖ ∧ E (F g) = g) ∧
  (∀ f, ∀ᵐ X ∂Operators.torusLaw p.N p.M,
    X ∈ p.domain → E f X = f (startAmbient (Paths.representative p.N p.M X))) ∧
  (∀ f, ∀ᵐ X ∂Operators.torusLaw p.N p.M, X ∉ p.domain → E f X = 0) ∧
  (∀ g, ∀ᵐ X ∂Operators.ambientLaw p.N, X ∉ euclideanDomain p → F g X = 0)

def jetTransport (p : Problem) (E : Operators.ContainerL2 p.N →L[ℂ] Hilbert p)
    (u : Operators.ContainerJet p.N) : Jet p :=
  Operators.makeJet (E (Operators.scalar u)) (fun d => E (Operators.gradient u d))

end SFLean.Full.Magnetic
