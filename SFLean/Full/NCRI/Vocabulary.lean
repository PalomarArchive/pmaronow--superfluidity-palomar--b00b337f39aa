module

public import SFLean.Full.Defs.Paths.AreaNodes
public import SFLean.Full.Defs.Operators.Gibbs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-! Concrete vocabulary for Chapter 11 and the deterministic part of Appendix A.
All path observables use PATH's single fixed dyadic area representative.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff
namespace SFLean.Full.NCRI

abbrev R3 := SFLean.Full.Defs.Paths.R3
abbrev Length := SFLean.Full.Defs.Paths.Length
abbrev Temperature := SFLean.Full.Operators.Temperature
abbrev Duration := SFLean.Full.Defs.Paths.Duration
abbrev Time := SFLean.Full.Defs.Paths.Time
abbrev Path := C(Time, R3)
abbrev ConfigurationPath (N : ℕ) := SFLean.Full.Defs.Paths.ContainerPath N
abbrev Sample (N : ℕ) := SFLean.Full.Defs.Paths.ContainerSample N
abbrev Cell := Fin 3 → ℤ
abbrev LatticeScale := {K : ℕ // 0 < K}
abbrev Rotation := R3 ≃ₗᵢ[ℝ] R3

def properRotation (Q : Rotation) : Prop := LinearMap.det Q.toLinearEquiv.toLinearMap = 1
def leb : Measure R3 := SFLean.Full.Defs.Paths.euclideanLebesgue
def geometric (Ω : Set R3) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty
def size (Ω : Set R3) : ℝ := (leb Ω).toReal
def dilate (L : Length) (Ω : Set R3) : Set R3 :=
  SFLean.Full.Defs.Paths.dilatedContainer Ω L
def rotate (Q : Rotation) (Ω : Set R3) : Set R3 := Q '' Ω
def radius (Ω : Set R3) (x₀ : R3) : ℝ := sSup ((fun y => ‖y-x₀‖) '' Ω)
def center (v : Cell) : R3 := WithLp.toLp 2 (fun c => (v c : ℝ))
def cell (v : Cell) : Set R3 :=
  {x | ∀ c, x c - (v c : ℝ) ∈ Ico (-1/2 : ℝ) (1/2)}
def interior (U : Set R3) (depth : ℝ) (v : Cell) : Prop :=
  center v ∈ U ∧ ∀ y ∈ Uᶜ, depth ≤ dist (center v) y
def height (R : ℝ) (K : ℕ) : ℕ := ⌊2*R*(K : ℝ)/Real.sqrt 3⌋₊ - 2
def innerCells (v : Cell) (H : ℕ) : Finset Cell := by
  classical
  exact (Finset.univ : Finset (Fin 3 → Fin H)).image (fun w c => v c + (w c : ℤ))
def innerRegion (v : Cell) (H : ℕ) : Set R3 :=
  ⋃ w ∈ innerCells v H, cell w
def e3 : R3 := EuclideanSpace.single 2 1

/-- Spatial choices are made before the probability base and time scale. -/
structure Spatial where
  alpha0 : ℝ
  ell : ℝ
  theta : ℝ
  b : ℝ
  Creg : ℝ

def spatialRanges (s : Spatial) : Prop :=
  2 ≤ s.alpha0 ∧ 0 < s.ell ∧ 0 < s.theta ∧ 3*s.theta < s.ell/2 ∧
    s.b ∈ Ioo 0 1 ∧ 0 < s.Creg
def density (Ω : Set R3) (N : ℕ) (L : Length) : ℝ :=
  (N : ℝ) / (L.val^3 * size Ω)
def referenceDensity (s : Spatial) (a ρ : ℝ) : ℝ :=
  s.alpha0 ^ (3/2 : ℝ) * (ρ*a^3) ^ (-(1/2) : ℝ)
def temperatureStar (s : Spatial) (a ρ : ℝ) : ℝ :=
  ρ*a / (16*Real.log (referenceDensity s a ρ))
def beta (T : Temperature) : Duration := ⟨T.val⁻¹, inv_pos.mpr T.property⟩
def unitLength : Length := ⟨1, by norm_num⟩
def latticeLength (K : LatticeScale) : Length := ⟨K.val, by exact_mod_cast K.property⟩
def law (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) :
    Measure (Sample N) := SFLean.Full.Defs.Paths.containerBose N L a Ω (beta T)
def mass (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) : ℝ≥0∞ :=
  SFLean.Full.Defs.Paths.containerPartition N L a Ω (beta T)
def configuration (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) :=
  SFLean.Full.Defs.Paths.containerAllowed N L a Ω
def area (N : ℕ) (x : Sample N) : R3 := SFLean.Full.Defs.Paths.area N 0 x
def directionalVariance (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (n : R3) : ℝ :=
  ProbabilityTheory.variance (fun x => inner ℝ n (area N x)) (law Ω N L a T)
def covariance (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) : Matrix (Fin 3) (Fin 3) ℝ :=
  SFLean.Full.Defs.Paths.covariance (law Ω N L a T) (area N)
def leastArea (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) : ℝ :=
  SFLean.Full.Defs.Paths.lambdaMin (covariance Ω N L a T)
def normalizedArea (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (ρ : ℝ) : ℝ := T.val * leastArea Ω N L a T / (ρ*L.val^5)
def inertia (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ :=
  SFLean.Full.Operators.physicalInertia N Ω L a T n x₀
def classicalInertia (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ :=
  SFLean.Full.Operators.physicalClassicalInertia N Ω L a T n x₀
def fraction (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature) (n x₀ : R3) : ℝ :=
  1 - inertia Ω N L a T n x₀ / classicalInertia Ω N L a T n x₀

def lowerLimit (u : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ c' < c, ∀ᶠ k in atTop, c' < u k

def cutoffMass (g : R3 → ℝ) : ℝ := ∫ x, g x ^ 2 ∂leb
def gradientSquare (g : R3 → ℝ) (x : R3) : ℝ := ‖fderiv ℝ g x‖ ^ 2
def cutoffEnergy (g : R3 → ℝ) : ℝ := (∫ x, gradientSquare g x ∂leb) / cutoffMass g
/-- Smooth bulk cutoff, P:4512–4515. The support and both integrals are explicit. -/
def bulkCutoff (Ω : Set R3) (g : R3 → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
  (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ Integrable (fun x => g x^2) leb ∧
  Integrable (gradientSquare g) leb ∧ 0 < cutoffMass g ∧ size Ω/2 ≤ cutoffMass g
def cutoffEnergies (Ω : Set R3) : Set ℝ :=
  {e | ∃ g, bulkCutoff Ω g ∧ e = cutoffEnergy g}
/-- A shape-only scale with one unit of energy slack, as permitted in Plan S §3.2. -/
def shapeScale (Ω : Set R3) : ℝ :=
  max 1 (max (size Ω ^ (-(1/3) : ℝ)) (Real.sqrt (sInf (cutoffEnergies Ω) + 1)))

def rotatedPath (Q : Rotation) (x : Path) : Path :=
  ⟨fun t => Q (x t), Q.continuous.comp x.continuous⟩
def rotatedSample (Q : Rotation) {N : ℕ} (x : Sample N) : Sample N :=
  (x.1, ⟨fun t i => Q (x.2 t i), by fun_prop⟩)
def scaledSample (s : ℝ) {N : ℕ} (x : Sample N) : Sample N :=
  (x.1, ⟨fun t i => s • x.2 t i, by fun_prop⟩)

end SFLean.Full.NCRI
