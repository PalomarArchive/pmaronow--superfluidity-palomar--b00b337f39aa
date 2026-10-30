module

public import SFLean.Full.Defs.Operators.Forms
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

/-! Min–max levels retain infinite values; positive heat sums precede every conversion. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

section Minmax
variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

def levelSup (s : J → H) (q : J → ℝ) (E : Submodule ℂ J) : EReal :=
  sSup {r | ∃ u : J, u ∈ E ∧ ‖s u‖ = 1 ∧ r = (q u : EReal)}

def minmax (s : J → H) (D : Set J) (q : J → ℝ) (k : ℕ) : EReal :=
  sInf {r | ∃ E : Submodule ℂ J, FiniteDimensional ℂ E ∧
    Module.finrank ℂ E = k + 1 ∧ (E : Set J) ⊆ D ∧ r = levelSup s q E}

def finiteLevels (s : J → H) (D : Set J) (q : J → ℝ) : Prop :=
  ∀ k, minmax s D q k ≠ ⊥ ∧ minmax s D q k ≠ ⊤
end Minmax

def heatWeight (t : ℝ) (e : EReal) : ℝ≥0∞ := by
  classical
  exact if e = ⊤ then 0 else if e = ⊥ then ⊤ else
    ENNReal.ofReal (Real.exp (-t * e.toReal))

def weightedHeatWeight (m : ℕ) (t : ℝ) (e : EReal) : ℝ≥0∞ := by
  classical
  exact if e = ⊤ then 0 else if e = ⊥ then ⊤ else
    ENNReal.ofReal (|e.toReal| ^ m * Real.exp (-t * e.toReal))

section Heat
variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

def heatSum (s : J → H) (D : Set J) (q : J → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, heatWeight t (minmax s D q k)

def weightedHeatSum (s : J → H) (D : Set J) (q : J → ℝ) (m : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, weightedHeatWeight m t (minmax s D q k)

def partition (s : J → H) (D : Set J) (q : J → ℝ) (T : Temperature) : ℝ≥0∞ :=
  heatSum s D q T.val⁻¹
end Heat

def freeEnergy (T : Temperature) (Z : ℝ≥0∞) : ℝ := by
  classical
  exact if Z ≠ 0 ∧ Z ≠ ⊤ then -T.val * Real.log Z.toReal else 0

section Eigenfamilies
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

/-- An ordered complete orthonormal weak eigenfamily, including multiplicities. -/
def IsEigenfamily (D : Set (FormJet H ι))
    (b : FormJet H ι → FormJet H ι → ℂ) (eigenvalues : ℕ → ℝ)
    (u : ℕ → FormJet H ι) : Prop :=
  (∀ k, u k ∈ D) ∧ Orthonormal ℂ (fun k => scalar (u k)) ∧
  (Submodule.span ℂ (Set.range (fun k => scalar (u k)))).topologicalClosure =
    physicalSpace D ∧ Monotone eigenvalues ∧
  ∀ k v, v ∈ D → b v (u k) = (eigenvalues k : ℂ) * inner ℂ (scalar v) (scalar (u k))

def IsMinmaxEigenfamily (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) (u : ℕ → FormJet H ι) : Prop :=
  finiteLevels scalar D q ∧
  IsEigenfamily D b (fun k => (minmax scalar D q k).toReal) u

/-- Selection is from the actual specified spectral problem, with a total fallback. -/
def spectralJets (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) : ℕ → FormJet H ι := by
  classical
  exact if h : ∃ u, IsMinmaxEigenfamily D q b u then Classical.choose h else fun _ => 0

def spectralWeight (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (T : Temperature) (k : ℕ) : ℝ :=
  Real.exp (-(minmax scalar D q k).toReal / T.val)

/-- Norm-convergent rank-one series is required by a separate construction node. -/
def heatOperator (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) (t : ℝ) : H →L[ℂ] H :=
  ∑' k : ℕ, (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
    InnerProductSpace.rankOne ℂ (scalar (spectralJets D q b k))
      (scalar (spectralJets D q b k))

def gibbsDensity (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) (T : Temperature) : H →L[ℂ] H := by
  classical
  let Z := partition scalar D q T
  exact if Z ≠ 0 ∧ Z ≠ ⊤ then (Z.toReal⁻¹ : ℂ) • heatOperator D q b T.val⁻¹ else 0

/-- Bounded-operator expectation in the spectral Gibbs state. -/
def gibbsOperatorExpectation (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) (T : Temperature) (B : H →L[ℂ] H) : ℂ := by
  classical
  let u := spectralJets D q b
  let w := spectralWeight D q T
  let Z := partition scalar D q T
  let terms := fun k => (w k : ℂ) * inner ℂ (scalar (u k)) (B (scalar (u k)))
  exact if Z ≠ 0 ∧ Z ≠ ⊤ ∧ Summable terms then (∑' k, terms k) / (Z.toReal : ℂ) else 0
end Eigenfamilies

def torusPartition (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (ϑ : R3) : ℝ≥0∞ :=
  partition scalar (torusFormDomain N L a) (twisted ϑ) T

def torusFreeEnergyVector (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (ϑ : R3) : ℝ :=
  freeEnergy T (torusPartition N L a T ϑ)

def torusFreeEnergy (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (θ : ℝ) : ℝ :=
  torusFreeEnergyVector N L a T (axialTwist θ)

/-- Ordinary two-sided real curvature; regularity is proved separately. -/
def superfluidFraction (N : ℕ) (_hN : 0 < N) (L : Length) (a : ℝ) (T : Temperature) : ℝ :=
  L.val ^ 2 / (2 * (N : ℝ)) * deriv (deriv (torusFreeEnergy N L a T)) 0

def containerPartition (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) (ω : ℝ) : ℝ≥0∞ :=
  partition scalar (containerFormDomain N U a) (rotating n center ω) T

def rotatingFreeEnergy (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature)
    (n center : R3) (ω : ℝ) : ℝ :=
  freeEnergy T (containerPartition N U a T n center ω)

def inertia (N : ℕ) (U : Set R3) (a : ℝ) (T : Temperature) (n center : R3) : ℝ :=
  -deriv (deriv (rotatingFreeEnergy N U a T n center)) 0

end SFLean.Full.Operators
