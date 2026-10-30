module

public import SFLean.Full.Defs.Paths.Measures
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Lifted winding and the Borel left-dyadic area representative, P:1294–1305. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
namespace SFLean.Full.Defs.Paths

def isLift (L : Length) (x : C(Time, Torus L)) (z : C(Time, R3)) : Prop :=
  ∀ t c, (z t c : AddCircle L.val) = x t c
def liftedPath (L : Length) (x : C(Time, Torus L)) : C(Time, R3) :=
  Classical.epsilon (isLift L x)
def displacement (L : Length) (x : C(Time, Torus L)) : R3 :=
  liftedPath L x oneTime - liftedPath L x zeroTime
def particlePath (N : ℕ) (L : Length) (x : ConfigurationPath N L) (i : Fin N) :
    C(Time, Torus L) := ⟨fun t => x t i, by fun_prop⟩
/-- W is defined on the paper's path space, independently of sector labels. -/
def winding (N : ℕ) (L : Length) (s : Sample N L) : R3 :=
  L.val⁻¹ • ∑ i, displacement L (particlePath N L s.2 i)
def cross3 (v w : R3) : R3 := WithLp.toLp 2 (crossProduct v w)
def meshTime (m k : ℕ) : Time :=
  ⟨min 1 ((k : ℝ) / (2 : ℝ) ^ m),
    le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) (by positivity)), min_le_left _ _⟩
def singleLeftSum (m : ℕ) (x₀ : R3) (x : C(Time, R3)) : R3 :=
  (1/2 : ℝ) • ∑ k ∈ Finset.range (2 ^ m),
    cross3 (x (meshTime m k) - x₀) (x (meshTime m (k+1)) - x (meshTime m k))
/-- Limit of the vector sums, set to zero precisely when that limit fails to exist. -/
def singleArea (x₀ : R3) (x : C(Time, R3)) : R3 := by
  classical
  exact if ∃ v, Tendsto (fun m => singleLeftSum m x₀ x) atTop (𝓝 v)
    then Classical.epsilon (fun v => Tendsto (fun m => singleLeftSum m x₀ x) atTop (𝓝 v))
    else 0
def containerParticlePath (N : ℕ) (x : ContainerPath N) (i : Fin N) : C(Time, R3) :=
  ⟨fun t => x t i, by fun_prop⟩
def area (N : ℕ) (x₀ : R3) (s : ContainerSample N) : R3 :=
  ∑ i, singleArea x₀ (containerParticlePath N s.2 i)
def directionalArea (N : ℕ) (x₀ n : R3) (s : ContainerSample N) : ℝ :=
  inner ℝ n (area N x₀ s)
def variance {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  ProbabilityTheory.variance f μ
def covariance {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → R3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ProbabilityTheory.covariance (fun x => f x i) (fun x => f x j) μ
def rayleigh (M : Matrix (Fin 3) (Fin 3) ℝ) (n : R3) : ℝ :=
  ∑ i, ∑ j, n i * M i j * n j
def lambdaMin (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  sInf {r | ∃ n : R3, ‖n‖ = 1 ∧ r = rayleigh M n}

end SFLean.Full.Defs.Paths
