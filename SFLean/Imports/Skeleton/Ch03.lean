module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import SFLean.Statements.Skeleton.Hypotheses

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SFLean.Skeleton

/-- Proposition 3.14 (`prop:id-winding`): selected Pollock–Ceperley identity and
both fraction bounds. The momentum representation and its variance identity are omitted. -/
def PropIdWindingStatement (W : World) : Prop :=
  ∀ (N : ℕ) (L a T : ℝ), 0 < N → 0 < L → 0 < a → 0 < T → W.cfg .torus N L a →
    let B := W.bose .torus N L a T
    B.fs = T * L ^ 2 / (2 * N) * B.variance .winding B.μ e1 ∧
    0 ≤ B.fs ∧ B.fs ≤ 1

/-- Theorem 3.10, second moment consequence (`thm:id-subgaussian`): isotropic winding covariance.
The probability and measurable winding-law normalization are retained from
Definition 3.7 and Theorem 3.10. Other exponential-moment and tail conclusions
are outside this selected projection.
-/
def IdWindingCovarianceStatement (W : World) : Prop :=
  NormalizedWindingLawHolds W ∧
  ∀ (N : ℕ) (L a T : ℝ), 0 < N → 0 < L → 0 < a → 0 < T → W.cfg .torus N L a →
    let B := W.bose .torus N L a T
    ∀ u : R3, B.variance .winding B.μ u = B.variance .winding B.μ e1 * ‖u‖ ^ 2 ∧
      B.variance .winding B.μ u ≤ 2 * (1 / T) * N * ‖u‖ ^ 2 / L ^ 2

/-- Proposition 3.16(3),(4) (`prop:id-rotation`): selected scalar area identity and
scalar inertia bounds. Path characteristic formulas, full tensors, centering,
reference-point independence and global free-energy bounds are omitted. -/
def PropIdRotationStatement (W : World) : Prop :=
  ∀ Ω : Container, Ω.Valid → ∀ (N : ℕ) (L a T : ℝ),
    0 < N → 0 < L → 0 < a → 0 < T → W.cfg (.box Ω) N L a →
    let B := W.bose (.box Ω) N L a T
    ∀ n x0 : R3, ‖n‖ = 1 →
      B.classicalInertia n x0 - B.inertia n x0 = T * B.variance .area B.μ n ∧
      0 ≤ B.inertia n x0 ∧ B.inertia n x0 ≤ B.classicalInertia n x0

/-- Lemma 3.6(3) and the proof of Theorem 1.2 (`lem:id-ck`, `thm:main-ncri`):
LC-Icl, positivity and the geometric upper bound for the classical inertia.
-/
def LCIclStatement (W : World) : Prop :=
  ∀ Ω : Container, Ω.Valid → ∀ (N : ℕ) (L a T : ℝ),
    0 < N → 0 < L → 0 < a → 0 < T → W.cfg (.box Ω) N L a →
    let B := W.bose (.box Ω) N L a T
    ∀ n x0 : R3, ‖n‖ = 1 → 0 < B.classicalInertia n x0 ∧
      B.classicalInertia n x0 ≤ N * L ^ 2 * Ω.radius x0 ^ 2 / 2

/-- Corollary 3.12 and the proof of Corollary 1.4 (`cor:id-scaling`, `cor:main-winding-scaling`):
LC-1.4, convergence of the normalized covariance along a distributional subsequence.
-/
def LCWindingLimitStatement (W : World) : Prop :=
  ∀ (N : ℕ → ℕ) (L : ℕ → ℝ) (a T ρ : ℝ), 0 < a → 0 < T → 0 < ρ →
    Tendsto (fun k => (N k : ℝ)) atTop atTop → Tendsto L atTop atTop →
    Tendsto (fun k => (N k : ℝ) / L k ^ 3) atTop (𝓝 ρ) →
    (∀ᶠ k in atTop, 0 < L k ∧ W.cfg .torus (N k) (L k) a) →
    ∀ (φ : ℕ → ℕ) (limit : ProbabilityMeasure R3), StrictMono φ →
      Tendsto (fun k => W.normalizedLaw (N (φ k)) (L (φ k)) a T ρ) atTop (𝓝 limit) →
      ∃ v : ℝ, Tendsto (fun k => 2 * ((N (φ k) : ℝ) / L (φ k) ^ 3 / ρ) *
        (W.bose .torus (N (φ k)) (L (φ k)) a T).fs) atTop (𝓝 v) ∧
        ∀ u : R3, MemLp (fun x : R3 => inner ℝ u x) 2 (limit : Measure R3) ∧
          ProbabilityTheory.variance (fun x : R3 => inner ℝ u x) (limit : Measure R3) = v * ‖u‖ ^ 2

end SFLean.Skeleton
