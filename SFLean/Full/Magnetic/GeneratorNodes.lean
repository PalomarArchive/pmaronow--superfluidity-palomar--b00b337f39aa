module

public import SFLean.Full.Magnetic.SemigroupNodes

@[expose] public section

/-! N12 is split into exit tails, phase remainders, Gaussian moments, and limits. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def liftedFreePath (p : Problem) (t : ℝ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) : Paths.ContainerPath p.N :=
  euclideanTrajectory p.N t (Paths.representative p.N p.M X) w

def freePhase (p : Problem) (t : ℝ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) : ℝ :=
  inner ℝ p.field (euclideanArea p.center (liftedFreePath p t X w))

def freePotential (p : Problem) (t : ℝ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) : ℝ :=
  t * ∫ s, p.potential
    (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w s)) ∂timeLaw

def freeAverage (p : Problem) (t : ℝ) (f : State p → ℂ) (X : State p) : ℂ :=
  ∫ w, Complex.exp (-Complex.I * (freePhase p t X w : ℂ) -
      (freePotential p t X w : ℂ)) *
    f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))
      ∂coordinateWiener p.N

def quadraticAverage (p : Problem) (t : ℝ) (f : State p → ℂ) (X : State p) : ℂ :=
  ∫ w, (1 - Complex.I * (freePhase p t X w : ℂ) -
      (freePhase p t X w : ℂ)^2 / 2 - (t*p.potential X : ℝ)) *
    f (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w Paths.oneTime))
      ∂coordinateWiener p.N

def freeApprox (p : Problem) (t : ℝ) (f : State p → ℂ) : Hilbert p :=
  toL2 (Operators.torusLaw p.N p.M) (freeAverage p t f)

def quadraticApprox (p : Problem) (t : ℝ) (f : State p → ℂ) : Hilbert p :=
  toL2 (Operators.torusLaw p.N p.M) (quadraticAverage p t f)

def GeneratorAt (p : Problem) : Prop :=
  ∀ f, Test p f →
    MemLp f 2 (Operators.torusLaw p.N p.M) ∧
    MemLp (testHamiltonian p f) 2 (Operators.torusLaw p.N p.M) ∧
    Tendsto (fun t : ℝ => t⁻¹ • (Operators.scalar (testJet p f) -
      transition p t (Operators.scalar (testJet p f)))) (𝓝[>] 0)
      (𝓝 (toL2 (Operators.torusLaw p.N p.M) (testHamiltonian p f)))

def N12ExitTailStatement : Prop :=
  ∀ p, Regular p → ∀ f, Test p f → ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ X ∈ tsupport f,
      coordinateWiener p.N {w | trajectory p t w X ∉ survival p} ≤
        ENNReal.ofReal (C*t^4)

def N12PhaseRemainderStatement : Prop :=
  N1AlgebraStatement → N3ConvergenceStatement → N7FreeMomentStatement →
  ∀ p, Regular p → ∀ f, Test p f →
    (∀ t : ℝ, 0 < t → MemLp (freeAverage p t f) 2 (Operators.torusLaw p.N p.M) ∧
      MemLp (quadraticAverage p t f) 2 (Operators.torusLaw p.N p.M)) ∧
    Tendsto (fun t : ℝ => t⁻¹ • (freeApprox p t f - quadraticApprox p t f))
      (𝓝[>] 0) (𝓝 0)

def N12GaussianTaylorStatement : Prop :=
  N7FreeMomentStatement → N7EndpointOrthogonalityStatement →
  ∀ p, Regular p → ∀ f, Test p f →
    MemLp f 2 (Operators.torusLaw p.N p.M) ∧
    MemLp (testHamiltonian p f) 2 (Operators.torusLaw p.N p.M) ∧
    Tendsto (fun t : ℝ => t⁻¹ • (Operators.scalar (testJet p f) - quadraticApprox p t f))
      (𝓝[>] 0) (𝓝 (toL2 (Operators.torusLaw p.N p.M) (testHamiltonian p f)))

def N12KillRemovalStatement : Prop :=
  N8ConstructionStatement → N12ExitTailStatement → N7FreeMomentStatement →
  ∀ p, Regular p → ∀ f, Test p f →
    Tendsto (fun t : ℝ => t⁻¹ • (freeApprox p t f -
      transition p t (Operators.scalar (testJet p f)))) (𝓝[>] 0) (𝓝 0)

def N12GeneratorStatement : Prop :=
  ∀ p, Regular p → GeneratorAt p

theorem assemble_generator (h1 : N1AlgebraStatement) (h3 : N3ConvergenceStatement)
    (h7 : N7FreeMomentStatement) (ho : N7EndpointOrthogonalityStatement)
    (h8 : N8ConstructionStatement) (hexit : N12ExitTailStatement)
    (hrem : N12PhaseRemainderStatement) (hgauss : N12GaussianTaylorStatement)
    (hkill : N12KillRemovalStatement) : N12GeneratorStatement := by
  intro p hp f hf
  obtain ⟨hmem, hH, hlim⟩ := hgauss h7 ho p hp f hf
  have hr := (hrem h1 h3 h7 p hp f hf).2
  have hk := hkill h8 hexit h7 p hp f hf
  refine ⟨hmem, hH, ?_⟩
  have h := (hlim.sub hr).add hk
  simp only [sub_zero, add_zero] at h
  convert h using 1
  funext t
  simp only [← smul_sub, ← smul_add]
  congr 1
  abel

end SFLean.Full.Magnetic
