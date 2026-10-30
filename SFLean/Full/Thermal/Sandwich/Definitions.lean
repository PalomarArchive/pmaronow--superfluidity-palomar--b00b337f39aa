module

public import SFLean.Full.Thermal.Sandwich.Trace
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-! Spectral Hamiltonians and bounded multipliers; every structure contains only data. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Hamiltonian (H I : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  basis : HilbertBasis I ℂ H
  energy : I → ℝ

def HeatRegular (K : Hamiltonian H I) : Prop :=
  (∃ B : ℝ, ∀ i, B ≤ K.energy i) ∧
    ∀ t : ℝ, 0 < t → Summable (fun i => Real.exp (-t * K.energy i))

def formDomain (K : Hamiltonian H I) : Set H :=
  {f | Summable (fun i => |K.energy i| * ‖inner ℂ (K.basis i) f‖ ^ 2)}

def operatorDomain (K : Hamiltonian H I) : Set H :=
  {f | Summable (fun i => K.energy i ^ 2 * ‖inner ℂ (K.basis i) f‖ ^ 2)}

def formPair (K : Hamiltonian H I) (f g : H) : ℂ :=
  ∑' i, (K.energy i : ℂ) * star (inner ℂ (K.basis i) f) * inner ℂ (K.basis i) g

def formValue (K : Hamiltonian H I) (f : H) : ℝ := (formPair K f f).re

def generator (K : Hamiltonian H I) (f : H) : H :=
  ∑' i, ((K.energy i : ℂ) * inner ℂ (K.basis i) f) • K.basis i

def heat (K : Hamiltonian H I) (t : ℝ) : H →L[ℂ] H :=
  if t = 0 then 1 else ∑' i, (Real.exp (-t * K.energy i) : ℂ) •
    InnerProductSpace.rankOne ℂ (K.basis i) (K.basis i)

def heatTrace (K : Hamiltonian H I) (t : ℝ) : ℝ :=
  ∑' i, Real.exp (-t * K.energy i)

def multiplier (A : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp ((t : ℂ) • A)

def fieldOperator (A G : H →L[ℂ] H) (δ : ℝ) : H →L[ℂ] H :=
  ((2 / δ : ℝ) : ℂ) • A + G

/-- The product rule is a form statement; it does not require an operator-domain rule. -/
def MultiplierProductRule (K : Hamiltonian H I) (A G : H →L[ℂ] H) : Prop :=
  (∀ (t : ℝ) f, f ∈ formDomain K → multiplier A t f ∈ formDomain K) ∧
  ∀ (t : ℝ) f, f ∈ formDomain K →
    formValue K f - t ^ 2 * (inner ℂ f (G f)).re ≤
      (formPair K (multiplier A t f) (multiplier A (-t) f)).re

def TiltedForm (K L : Hamiltonian H I) (A G : H →L[ℂ] H) (δ : ℝ) : Prop :=
  formDomain L = formDomain K ∧
    ∀ f ∈ formDomain K, ∀ g ∈ formDomain K,
      formPair L f g = formPair K f g - inner ℂ f (fieldOperator A G δ g)

structure SandwichData (H I : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  base : Hamiltonian H I
  tilted : Hamiltonian H I
  A : H →L[ℂ] H
  G : H →L[ℂ] H
  time : ℝ

def ValidSandwich (S : SandwichData H I) : Prop :=
  0 < S.time ∧ HeatRegular S.base ∧ HeatRegular S.tilted ∧
    S.A.IsSymmetric ∧ S.G.IsPositive ∧ MultiplierProductRule S.base S.A S.G ∧
      TiltedForm S.base S.tilted S.A S.G S.time

def sandwich (S : SandwichData H I) : H →L[ℂ] H :=
  multiplier S.A 1 * heat S.base S.time * multiplier S.A 1

def evolution (S : SandwichData H I) (s : ℝ) : H →L[ℂ] H :=
  multiplier S.A (-1 + 2 * s / S.time) * heat S.base s * multiplier S.A 1

def lowestEnergySum (K : Hamiltonian H I) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ j : Fin k ↪ I, r = ∑ i, K.energy (j i)}

def gram {k : ℕ} (v : Fin k → H) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => inner ℂ (v i) (v j)

def formMatrix {k : ℕ} (K : Hamiltonian H I) (v : Fin k → H) :
    Matrix (Fin k) (Fin k) ℂ := fun i j => formPair K (v i) (v j)

def gramLog {k : ℕ} (S : SandwichData H I) (v : Fin k → H) (s : ℝ) : ℝ :=
  Real.log (gram (fun i => evolution S s (v i))).det.re

def PositiveSpectrum (T : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (x : I → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ r : ℝ, 0 < r → {i | r ≤ x i}.Finite) ∧
    ∀ i, T (b i) = (x i : ℂ) • b i

/-- A zero-padded decreasing list also covers finite-dimensional spaces and kernels. -/
def Resolution (T : H →L[ℂ] H) (v : ℕ → H) (x : ℕ → ℝ) : Prop :=
  Antitone x ∧ (∀ i, 0 ≤ x i) ∧
    (∀ i, ‖v i‖ = if x i = 0 then 0 else 1) ∧
    (∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0) ∧
    ∀ f, HasSum (fun i => ((x i : ℂ) * inner ℂ (v i) f) • v i) (T f)

def hinge (u h : ℝ) : ℝ := max (u - h) 0

def hingeSum (u : I → ℝ) (h : ℝ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (hinge (u i) h)

def realLaw : Measure ℝ := (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar

def LipschitzSandwichStatement (S : SandwichData H I) : Prop :=
  ValidSandwich S → ∀ q : ℝ, 0 < q →
    FinitePowerTrace S.base.basis (sandwich S) q ∧
      powerTrace S.base.basis (sandwich S) q ≤ heatTrace S.tilted (q * S.time)

end SFLean.Full.Thermal.Sandwich
