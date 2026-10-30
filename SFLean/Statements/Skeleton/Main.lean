module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import SFLean.Statements.Skeleton.Model

@[expose] public section

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace SFLean.Skeleton

/-- Theorems 1.1–1.2 (`thm:main-stiffness`, `thm:main-ncri`): finite size density. -/
def density (d : Domain) (N : ℕ) (L : ℝ) : ℝ := N / (L ^ 3 * d.unitSize)
/-- Theorems 1.1–1.2 (`thm:main-stiffness`, `thm:main-ncri`): all thermodynamic sequences. -/
def ThermodynamicSequence (d : Domain) (N : ℕ → ℕ) (L : ℕ → ℝ) (ρ : ℝ) : Prop :=
  Tendsto (fun k => (N k : ℝ)) atTop atTop ∧ Tendsto L atTop atTop ∧
  Tendsto (fun k => density d (N k) (L k)) atTop (𝓝 ρ)
/-- Convention 5 (`thm:main-stiffness`): lower limit in its primary eventual formulation. -/
def LiminfGe (u : ℕ → ℝ) (c : ℝ) : Prop := ∀ c' < c, ∀ᶠ k in atTop, c' < u k

/-- Remark 1.7 (`rem:intro-uniform`): the torus bound with fixed shared constants. -/
def UniformStiffnessHolds (W : World) (α0 c0 c1 : ℝ) : Prop :=
  ∀ a ρ1 ρ2 : ℝ, 0 < a → 0 < ρ1 → ρ1 ≤ ρ2 → ρ2 * a ^ 3 ≤ 2 * c0 →
    ∃ L0 > 0, ∀ L ≥ L0, ∀ N : ℕ, density .torus N L ∈ Set.Icc ρ1 ρ2 →
      ∀ T : ℝ, 0 < T → T ≤ Tstar kappaT α0 a (density .torus N L) →
        W.cfg .torus N L a ∧ c1 * (density .torus N L * a ^ 3) ^ (3 / 8 : ℝ) ≤
          (W.bose .torus N L a T).fs

/-- Theorem 1.1 proof (`thm:main-stiffness`): primary eventual bound with moving density. -/
def EventualStiffnessHolds (W : World) (α0 c0 c1 : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ * a ^ 3 ≤ c0 →
    ∀ T : ℝ, 0 < T → T < Tstar kappaT α0 a ρ →
      ∀ (N : ℕ → ℕ) (L : ℕ → ℝ), ThermodynamicSequence .torus N L ρ →
        ∀ᶠ k in atTop, 0 < L k ∧ 0 < N k ∧ W.cfg .torus (N k) (L k) a ∧
          c1 * (density .torus (N k) (L k) * a ^ 3) ^ (3 / 8 : ℝ) ≤
            (W.bose .torus (N k) (L k) a T).fs

/-- Theorem 1.1 (`thm:main-stiffness`): the printed real lower limit for every sequence. -/
def MainStiffnessHolds (W : World) (α0 c0 c1 : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ * a ^ 3 ≤ c0 →
    ∀ T : ℝ, 0 < T → T < Tstar kappaT α0 a ρ →
      ∀ (N : ℕ → ℕ) (L : ℕ → ℝ), ThermodynamicSequence .torus N L ρ →
        LiminfGe (fun k => (W.bose .torus (N k) (L k) a T).fs)
          (c1 * (ρ * a ^ 3) ^ (3 / 8 : ℝ)) ∧
        c1 * (ρ * a ^ 3) ^ (3 / 8 : ℝ) ≤
          liminf (fun k => (W.bose .torus (N k) (L k) a T).fs) atTop

/-- Corollary 1.4, lower covariance bound (`cor:main-winding-scaling`), with the theorem's constants.
All probability laws are quantified, with actual weak convergence of the
normalized winding laws and actual directional variance. The L2 conclusion
makes the covariance meaningful. Moment bounds, zero mean and the upper
covariance inequality are outside this lower-half statement.
-/
def WindingScalingLowerHolds (W : World) (α0 c0 c1 : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ * a ^ 3 ≤ c0 →
    ∀ T : ℝ, 0 < T → T < Tstar kappaT α0 a ρ →
      ∀ (N : ℕ → ℕ) (L : ℕ → ℝ), ThermodynamicSequence .torus N L ρ →
        ∀ (φ : ℕ → ℕ) (limit : ProbabilityMeasure R3), StrictMono φ →
          Tendsto (fun k => W.normalizedLaw (N (φ k)) (L (φ k)) a T ρ) atTop (𝓝 limit) →
          ∀ u : R3, MemLp (fun x : R3 => inner ℝ u x) 2 (limit : Measure R3) ∧
            2 * c1 * (ρ * a ^ 3) ^ (3 / 8 : ℝ) * ‖u‖ ^ 2 ≤
              ProbabilityTheory.variance (fun x : R3 => inner ℝ u x) (limit : Measure R3)

/-- Theorem 1.1 and its proof (`thm:main-stiffness`): printed lower limit plus the eventual finite-size consequence. -/
def ThmMainStiffnessStatement (W : World) (α0 : ℝ) : Prop :=
  ∃ c0 > 0, ∃ c1 > 0, EventualStiffnessHolds W α0 c0 c1 ∧ MainStiffnessHolds W α0 c0 c1
/-- Remark 1.7 (`rem:intro-uniform`), with the same fixed constants as Theorem 1.1. -/
def RemIntroUniformStatement (W : World) (α0 c0 c1 : ℝ) : Prop := UniformStiffnessHolds W α0 c0 c1
/-- Corollary 1.4 (`cor:main-winding-scaling`), lower half only. -/
def CorMainWindingScalingLowerStatement (W : World) (α0 c0 c1 : ℝ) : Prop :=
  WindingScalingLowerHolds W α0 c0 c1

/-- Theorem 1.2 (`eq:intro-area-cov`): area variance in physical units. -/
def normalizedArea (W : World) (Ω : Container) (N : ℕ) (L a T ρ : ℝ) : ℝ :=
  (W.bose (.box Ω) N L a T).lambdaMin / ((1 / T) * ρ * L ^ 5)
/-- Theorem 1.2 (`eq:intro-ncri`): rotational inertia fraction for a fixed unit direction. -/
def ncriFraction (W : World) (Ω : Container) (N : ℕ) (L a T : ℝ) (n x0 : R3) : ℝ :=
  1 - (W.bose (.box Ω) N L a T).inertia n x0 /
    (W.bose (.box Ω) N L a T).classicalInertia n x0

/-- Remark 1.7 (`rem:intro-uniform`): the simultaneous finite size container conclusions. -/
def NcriPointHolds (W : World) (Ω : Container) (N : ℕ) (L a T c1 : ℝ) : Prop :=
  W.cfg (.box Ω) N L a ∧
  c1 * (density (.box Ω) N L * a ^ 3) ^ (3 / 8 : ℝ) ≤
    normalizedArea W Ω N L a T (density (.box Ω) N L) ∧
  ∀ n x0 : R3, ‖n‖ = 1 →
    0 < (W.bose (.box Ω) N L a T).classicalInertia n x0 ∧
    2 * c1 / (Ω.size * Ω.radius x0 ^ 2) * (density (.box Ω) N L * a ^ 3) ^ (3 / 8 : ℝ) ≤
      ncriFraction W Ω N L a T n x0

/-- Remark 1.7 (`rem:intro-uniform`): uniform container bounds at fixed constants. -/
def UniformNcriHolds (W : World) (α0 : ℝ) (Ω : Container) (c0 c1 : ℝ) : Prop :=
  ∀ a ρ1 ρ2 : ℝ, 0 < a → 0 < ρ1 → ρ1 ≤ ρ2 → ρ2 * a ^ 3 ≤ 2 * c0 →
    ∃ L0 > 0, ∀ L ≥ L0, ∀ N : ℕ, density (.box Ω) N L ∈ Set.Icc ρ1 ρ2 →
      ∀ T : ℝ, 0 < T → T ≤ Tstar kappaT α0 a (density (.box Ω) N L) →
        NcriPointHolds W Ω N L a T c1

/-- Theorem 1.2 proof (`thm:main-ncri`): moving density bound, simultaneous in every axis. -/
def EventualNcriHolds (W : World) (α0 : ℝ) (Ω : Container) (c0 c1 : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ * a ^ 3 ≤ c0 →
    ∀ T : ℝ, 0 < T → T < Tstar kappaT α0 a ρ →
      ∀ (N : ℕ → ℕ) (L : ℕ → ℝ), ThermodynamicSequence (.box Ω) N L ρ →
        ∀ᶠ k in atTop, 0 < L k ∧ 0 < N k ∧ NcriPointHolds W Ω (N k) (L k) a T c1

/-- Theorem 1.2 (`thm:main-ncri`): both printed lower limits and both eventual lower limits. -/
def MainNcriHolds (W : World) (α0 : ℝ) (Ω : Container) (c0 c1 : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ * a ^ 3 ≤ c0 →
    ∀ T : ℝ, 0 < T → T < Tstar kappaT α0 a ρ →
      ∀ (N : ℕ → ℕ) (L : ℕ → ℝ), ThermodynamicSequence (.box Ω) N L ρ →
        LiminfGe (fun k => normalizedArea W Ω (N k) (L k) a T ρ)
          (c1 * (ρ * a ^ 3) ^ (3 / 8 : ℝ)) ∧
        c1 * (ρ * a ^ 3) ^ (3 / 8 : ℝ) ≤
          liminf (fun k => normalizedArea W Ω (N k) (L k) a T ρ) atTop ∧
        ∀ n x0 : R3, ‖n‖ = 1 →
          let b := 2 * c1 / (Ω.size * Ω.radius x0 ^ 2) * (ρ * a ^ 3) ^ (3 / 8 : ℝ)
          LiminfGe (fun k => ncriFraction W Ω (N k) (L k) a T n x0) b ∧
          b ≤ liminf (fun k => ncriFraction W Ω (N k) (L k) a T n x0) atTop

/-- Theorem 1.2 and its proof (`thm:main-ncri`): printed lower limits plus the eventual finite-size consequence. -/
def ThmMainNcriStatement (W : World) (α0 : ℝ) : Prop :=
  ∀ Ω : Container, Ω.Valid → ∃ c0 > 0, ∃ c1 > 0,
    EventualNcriHolds W α0 Ω c0 c1 ∧ MainNcriHolds W α0 Ω c0 c1

/-- Theorems 1.1–1.2, Remark 1.7 and Corollary 1.4 (`thm:main-stiffness`, `thm:main-ncri`):
alpha0 is bound once, and the torus constants are shared by all three torus conclusions.
-/
def MainStatement (W : World) : Prop :=
  ∃ α0 ≥ 2,
    (∃ c0 > 0, ∃ c1 > 0, UniformStiffnessHolds W α0 c0 c1 ∧
      EventualStiffnessHolds W α0 c0 c1 ∧ MainStiffnessHolds W α0 c0 c1 ∧
      WindingScalingLowerHolds W α0 c0 c1) ∧
    ∀ Ω : Container, Ω.Valid → ∃ c0 > 0, ∃ c1 > 0,
      UniformNcriHolds W α0 Ω c0 c1 ∧ EventualNcriHolds W α0 Ω c0 c1 ∧ MainNcriHolds W α0 Ω c0 c1

end SFLean.Skeleton
