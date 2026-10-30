module

public import SFLean.Full.Defs.Operators.Spectral
public import SFLean.Full.Defs.Paths.Observables
public import SFLean.Statements.Normal.Model
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-! Chapter 4: the exact nearest-neighbor orbital and the distinguished-particle form. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Operators

def singleLaw (L : Length) : Measure (Torus L) := Measure.pi (fun _ => circleLaw L)

def cutoff (a r : ℝ) : ℝ := min 1 (max 0 (r - 2 * a) / a)

def nearestCutoff (n : ℕ) (L : Length) (a : ℝ)
    (X : Configuration n L) (y : Torus L) : ℝ :=
  if n = 0 then 1 else sInf (Set.range (fun i => cutoff a (torusDistance L y (X i))))

def rawOrbital (n : ℕ) (L : Length) (a : ℝ)
    (X : Configuration n L) (y : Torus L) : ℝ :=
  (Real.sqrt (L.val ^ 3))⁻¹ * nearestCutoff n L a X y

def orbitalMass (n : ℕ) (L : Length) (a : ℝ) (X : Configuration n L) : ℝ :=
  ∫ y, rawOrbital n L a X y ^ 2 ∂singleLaw L

def orbital (n : ℕ) (L : Length) (a : ℝ)
    (X : Configuration n L) (y : Torus L) : ℝ :=
  rawOrbital n L a X y / Real.sqrt (orbitalMass n L a X)

def exclusion (n : ℕ) (L : Length) (a : ℝ) : ℝ :=
  36 * Real.pi * n * a ^ 3 / L.val ^ 3

def gradientCost (n : ℕ) (L : Length) (a : ℝ) : ℝ :=
  (152 * Real.pi / 3) * (n * a / ((1 - exclusion n L a) * L.val ^ 3))

def insert {n : ℕ} {L : Length} (X : Configuration n L) (y : Torus L) :
    Configuration (n + 1) L := Fin.cons y X

def tailConfiguration {n : ℕ} {L : Length} (Z : Configuration (n + 1) L) :
    Configuration n L := fun i => Z i.succ

def oldPermute {n : ℕ} {L : Length} (σ : Equiv.Perm (Fin n))
    (Z : Configuration (n + 1) L) : Configuration (n + 1) L :=
  Fin.cons (Z 0) (fun i => Z (σ i).succ)

def distinguishedSmoothJets (n : ℕ) (L : Length) (a : ℝ) : Set (TorusJet (n + 1) L) :=
  {u | ∃ f : Configuration (n + 1) L → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => f (project (n + 1) L Y)) ∧
    HasCompactSupport f ∧ tsupport f ⊆ torusAllowed (n + 1) L a ∧
    (∀ (σ : Equiv.Perm (Fin n)) Z, f (oldPermute σ Z) = f Z) ∧
    ∃ hf : MemLp f 2 (torusLaw (n + 1) L),
    ∃ hg : ∀ p, MemLp (torusDerivative (n + 1) L f p) 2 (torusLaw (n + 1) L),
      u = makeJet (hf.toLp f) (fun p => (hg p).toLp (torusDerivative (n + 1) L f p))}

def distinguishedDomain (n : ℕ) (L : Length) (a : ℝ) : Set (TorusJet (n + 1) L) :=
  closure (distinguishedSmoothJets n L a)

def distinguishedHeat (n : ℕ) (L : Length) (a β : ℝ) : ℝ≥0∞ :=
  heatSum scalar (distinguishedDomain n L a) kinetic β

/-- The zero-particle convention is literal, including when no infinite eigenfamily exists. -/
def canonicalHeat (n : ℕ) (L : Length) (a β : ℝ) : ℝ≥0∞ :=
  if n = 0 then 1 else heatSum scalar (torusFormDomain n L a) kinetic β

def canonicalZ (n : ℕ) (L : Length) (a β : ℝ) : ℝ := (canonicalHeat n L a β).toReal

def momentum (L : Length) (k : Fin 3 → ℤ) : R3 :=
  WithLp.toLp 2 (fun c => (2 * Real.pi / L.val) * (k c : ℝ))

def character (L : Length) (k : Fin 3 → ℤ) (y : Torus L) : ℂ :=
  Complex.exp (Complex.I * ((∑ c, momentum L k c *
    (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (y c)).val : ℝ) : ℂ))

def freeHeat (L : Length) (β : ℝ) : ℝ≥0∞ :=
  ∑' k : Fin 3 → ℤ, ENNReal.ofReal (Real.exp (-β * ‖momentum L k‖ ^ 2))

/-- Distributional derivatives on the full torus. All test integrals have explicit regularity. -/
def HasWeakGradient (n : ℕ) (L : Length) (f : Configuration n L → ℂ)
    (g : Direction n → TorusL2 n L) : Prop :=
  MemLp f 2 (torusLaw n L) ∧
  ∀ τ : Configuration n L → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)) →
    ∀ p : Direction n,
      Integrable (fun Z => f Z * torusDerivative n L τ p Z) (torusLaw n L) ∧
      Integrable (fun Z => g p Z * τ Z) (torusLaw n L) ∧
      (∫ Z, f Z * torusDerivative n L τ p Z ∂torusLaw n L) =
        -(∫ Z, g p Z * τ Z ∂torusLaw n L)

def weakGradient (n : ℕ) (L : Length) (f : Configuration n L → ℂ) :
    Direction n → TorusL2 n L := Classical.epsilon (HasWeakGradient n L f)

def asL2 {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) : Lp ℂ 2 μ := by
  classical
  exact if h : MemLp f 2 μ then h.toLp f else 0

def functionJet (n : ℕ) (L : Length) (f : Configuration n L → ℂ) : TorusJet n L :=
  makeJet (asL2 (torusLaw n L) f) (weakGradient n L f)

def orbitalFunction (n : ℕ) (L : Length) (a : ℝ) : Configuration (n + 1) L → ℂ :=
  fun Z => (orbital n L a (tailConfiguration Z) (Z 0) : ℂ)

def rawFunction (n : ℕ) (L : Length) (a : ℝ) : Configuration (n + 1) L → ℂ :=
  fun Z => (rawOrbital n L a (tailConfiguration Z) (Z 0) : ℂ)

def orbitalGradient (n : ℕ) (L : Length) (a : ℝ) :
    Direction (n + 1) → TorusL2 (n + 1) L := weakGradient (n + 1) L (orbitalFunction n L a)

def rawGradient (n : ℕ) (L : Length) (a : ℝ) :
    Direction (n + 1) → TorusL2 (n + 1) L := weakGradient (n + 1) L (rawFunction n L a)

def orbitalEnergy (n : ℕ) (L : Length) (a : ℝ) (X : Configuration n L) : ℝ :=
  ∑ p : Direction (n + 1), ∫ y, ‖orbitalGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L

def eigenJet (n : ℕ) (L : Length) (a : ℝ) : ℕ → TorusJet n L :=
  spectralJets (torusFormDomain n L a) kinetic kineticPair

def trialFunction (n : ℕ) (L : Length) (a : ℝ) (k : ℕ) (p : Fin 3 → ℤ) :
    Configuration (n + 1) L → ℂ :=
  fun Z => scalar (eigenJet n L a k) (tailConfiguration Z) *
    orbitalFunction n L a Z * character L p (Z 0)

def trialJet (n : ℕ) (L : Length) (a : ℝ) (k : ℕ) (p : Fin 3 → ℤ) :
    TorusJet (n + 1) L := functionJet (n + 1) L (trialFunction n L a k p)

def trialHeat (n : ℕ) (L : Length) (a β : ℝ) (k : ℕ) (p : Fin 3 → ℤ) : ℝ :=
  (inner ℂ (scalar (trialJet n L a k p))
    (heatOperator (distinguishedDomain n L a) kinetic kineticPair β
      (scalar (trialJet n L a k p)))).re

end SFLean.Full.Normal
