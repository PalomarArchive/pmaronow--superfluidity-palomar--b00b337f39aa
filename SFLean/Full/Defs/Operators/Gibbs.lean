module

public import SFLean.Full.Defs.Operators.Spectral

@[expose] public section

/-! Spectral multiplication expectations; the inertia multiplier is restricted to the domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

section Multipliers
variable {X : Type*} [MeasurableSpace X]

def multiplicationMoment (μ : Measure X) (b : X → ℝ) (ψ : Lp ℂ 2 μ) : ℝ := by
  classical
  let f := fun x => b x * ‖ψ x‖ ^ 2
  exact if Integrable f μ then ∫ x, f x ∂μ else 0

variable {ι : Type*} [Fintype ι]

def gibbsExpectation (μ : Measure X) (D : Set (FormJet (Lp ℂ 2 μ) ι))
    (q : FormJet (Lp ℂ 2 μ) ι → ℝ)
    (b : FormJet (Lp ℂ 2 μ) ι → FormJet (Lp ℂ 2 μ) ι → ℂ)
    (T : Temperature) (observable : X → ℝ) : ℝ := by
  classical
  let u := spectralJets D q b
  let w := spectralWeight D q T
  let Z := partition scalar D q T
  let terms := fun k => w k * multiplicationMoment μ observable (scalar (u k))
  exact if Z ≠ 0 ∧ Z ≠ ⊤ ∧ Summable terms then (∑' k, terms k) / Z.toReal else 0
end Multipliers

def radiusSquared {N : ℕ} (n center : R3) (X : Ambient N) : ℝ :=
  ∑ j : Fin N, ‖cross3 n (position X j - center)‖ ^ 2

/-- Zero extension makes the physical bounded observable an ambient bounded multiplier. -/
def radiusObservable (N : ℕ) (U : Set R3) (a : ℝ) (n center : R3) : Ambient N → ℝ := by
  classical
  exact (containerAllowed N U a).indicator (radiusSquared n center)

def classicalInertia (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) : ℝ :=
  (1 / 2 : ℝ) * gibbsExpectation (ambientLaw N) (containerFormDomain N U a)
    kinetic kineticPair T (radiusObservable N U a n center)

def physicalRotatingFreeEnergy (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) (ω : ℝ) : ℝ :=
  rotatingFreeEnergy N (dilate L Ω) a T n (L.val • x₀) ω

def physicalInertia (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ :=
  inertia N (dilate L Ω) a T n (L.val • x₀)

def physicalClassicalInertia (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ :=
  classicalInertia N (dilate L Ω) a T n (L.val • x₀)

def ncriFraction (N : ℕ) (Ω : Set R3) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ := by
  classical
  let Icl := physicalClassicalInertia N Ω L a T n x₀
  exact if 0 < Icl then 1 - physicalInertia N Ω L a T n x₀ / Icl else 0

end SFLean.Full.Operators
