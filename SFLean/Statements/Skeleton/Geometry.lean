module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import SFLean.Statements.Skeleton.Formulas

@[expose] public section

noncomputable section
namespace SFLean.Skeleton

/-- Chapter 1 (`sec:intro-results`): Euclidean three space, with its Euclidean norm. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)
/-- Theorem 1.2 (`thm:main-ncri`): canonical three-dimensional Lebesgue law,
normalized by the coordinate orthonormal basis. Every spatial measure below names this law. -/
def leb3 : MeasureTheory.Measure R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar

/-- Chapter 11 (`sec:ncri-rotation`): a linear coordinate map before the rotation test. -/
abbrev Rotation := R3 →ₗ[ℝ] R3
/-- Lemma 11.3 (`lem:ncri-rotation`): membership in SO(3). -/
def IsRotation (Θ : Rotation) : Prop :=
  LinearMap.det Θ = 1 ∧ ∀ x : R3, ‖Θ x‖ = ‖x‖
/-- Chapter 11 (`sec:ncri-setting`): the third coordinate unit vector. -/
def e3 : R3 := EuclideanSpace.single 2 1
/-- Chapter 10 (`sec:stiff-setting`): the first coordinate unit vector. -/
def e1 : R3 := EuclideanSpace.single 0 1

/-- Chapter 1 (`sec:intro-results`): container geometry, with named size and radius functionals.
The validity predicate identifies size with the finite measure of the carrier under leb3.
-/
structure Container where
  /-- The subset Omega of Euclidean space. -/
  carrier : Set R3
  /-- The named size of Omega. -/
  size : ℝ
  /-- The point used for the inscribed ball in Section 11.1. -/
  center : R3
  /-- The radius R_in in Section 11.1. -/
  Rin : ℝ
  /-- The radius R_Omega(x0) in Theorem 1.2. -/
  radius : R3 → ℝ

/-- Theorem 1.2 (`thm:main-ncri`): nonempty bounded open container and its chosen ball.
The radius supremum is included so the inertia denominator is meaningful.
-/
def Container.Valid (Ω : Container) : Prop :=
  IsOpen Ω.carrier ∧ Bornology.IsBounded Ω.carrier ∧ Ω.carrier.Nonempty ∧
  0 < Ω.size ∧ 0 < Ω.Rin ∧ Metric.closedBall Ω.center (2 * Ω.Rin) ⊆ Ω.carrier ∧
  (∀ x0 : R3, 0 < Ω.radius x0 ∧ Ω.radius x0 = sSup {r | ∃ y ∈ Ω.carrier, r = ‖y - x0‖}) ∧
  leb3 Ω.carrier < ⊤ ∧ Ω.size = (leb3 Ω.carrier).toReal

/-- Chapters 10–11 (`sec:stiff-setting`, `sec:ncri-setting`): the two geometries. -/
inductive Domain where
  | torus
  | box (Ω : Container)

/-- Equation (8.1) (`eq:thermal-window`) and (11.1): size of the unit reference region. -/
def Domain.unitSize : Domain → ℝ
  | .torus => 1
  | .box Ω => Ω.size

/-- Equation (8.1) (`eq:thermal-window`): spatial constants in their order of choice. -/
structure Spatial where
  /-- The density coefficient alpha0, chosen first. -/
  α0 : ℝ
  /-- The lower count coefficient ell, chosen second. -/
  ℓ : ℝ
  /-- The close count coefficient theta0, chosen third. -/
  θ0 : ℝ
  /-- The separation coefficient b0, chosen fourth. -/
  b0 : ℝ
  /-- The regularity coefficient, chosen last. -/
  Creg : ℝ

/-- Section 8.1 (`sec:thermal-setting`): explicit numerical requirements on spatial choices. -/
def Spatial.Basic (sc : Spatial) : Prop :=
  2 ≤ sc.α0 ∧ 0 < sc.ℓ ∧ 0 < sc.θ0 ∧ 3 * sc.θ0 < sc.ℓ / 2 ∧
  sc.b0 ∈ Set.Ioo 0 1 ∧ 0 < sc.Creg

/-- Equation (8.1) (`eq:thermal-window`): scaled variables, with density derived from N. -/
structure ScaledParams where
  /-- Equation (8.1) (`eq:thermal-window`): the recorded K datum or requirement, with its displayed dependencies. -/
  K : ℕ
  /-- Equation (8.1) (`eq:thermal-window`): the recorded N datum or requirement, with its displayed dependencies. -/
  N : ℕ
  /-- Equation (8.1) (`eq:thermal-window`): the recorded α datum or requirement, with its displayed dependencies. -/
  α : ℝ
  /-- Equation (8.1) (`eq:thermal-window`): the recorded T datum or requirement, with its displayed dependencies. -/
  T : ℝ
  /-- Equation (8.1) (`eq:thermal-window`): the recorded t datum or requirement, with its displayed dependencies. -/
  t : ℝ
  /-- Equation (8.1) (`eq:thermal-window`): the recorded m datum or requirement, with its displayed dependencies. -/
  m : ℕ
  /-- Equation (8.1) (`eq:thermal-window`): the recorded M datum or requirement, with its displayed dependencies. -/
  M : ℕ

/-- Equations (8.1), (11.1) (`eq:ncri-scaled`): density uses the size of the region. -/
def ScaledParams.D (q : ScaledParams) (d : Domain) : ℝ :=
  (q.N : ℝ) / ((q.K : ℝ) ^ 3 * d.unitSize)
/-- Equation (8.1) (`eq:thermal-window`): inverse temperature. -/
def ScaledParams.β (q : ScaledParams) : ℝ := 1 / q.T
/-- Section 10.1 (`sec:stiff-setting`): full slab duration. -/
def ScaledParams.δ (q : ScaledParams) : ℝ := 2 * q.t
/-- Equation (8.1) (`eq:thermal-window`): scaled exclusion distance. -/
def ScaledParams.r (q : ScaledParams) (d : Domain) : ℝ := q.α / q.D d
/-- Proposition 5.6 (`prop:var-one-slab`): number of full slabs. -/
def ScaledParams.nbeta (q : ScaledParams) : ℕ := ⌊q.β / q.δ⌋₊

end SFLean.Skeleton
