module

public import SFLean.Full.Challenge.V2.NormalOperators

@[expose] public section

/-! Definition companion of the independent comparison entry.
Gaussian-series construction: openai/math@1581d4cb, Apache-2.0. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Challenge.V2.Normal

/-- Positive inverse temperature, β = 1/T. -/
def duration (T : Operators.Temperature) : Paths.Duration :=
  ⟨T.val⁻¹, inv_pos.mpr T.property⟩

/-- The high-temperature endpoint in Theorem 1.5 (`thm:main-normal`). -/
def highTemperature (ε ρ : ℝ) : ℝ :=
  (1 + ε) * 4 * Real.pi * Real.rpow ρ (2 / 3 : ℝ)

/-- The exact 57 response bound, equation (`eq:intro-normal`), P:598–600. -/
def responseBound (ε L T : ℝ) : ℝ :=
  57 * Real.rpow (L ^ 2 * T / (4 * Real.pi)) (3 / 4 : ℝ) *
    Real.exp (-(L / 4) * Real.sqrt (T * Real.log (1 + ε)))

/-- The exact 190 winding-event bound, P:601. -/
def windingProbabilityBound (ε L T : ℝ) : ℝ :=
  190 * Real.rpow (L ^ 2 * T / (4 * Real.pi)) (3 / 2 : ℝ) *
    Real.exp (-(L / 2) * Real.sqrt (T * Real.log (1 + ε)))

/-- First winding coordinate, with the convention 0 : Fin 3 for the paper's W₁. -/
def firstWinding (N : ℕ) (L : Paths.Length) (s : Paths.Sample N L) : ℝ :=
  Paths.winding N L s 0

/-- Analytic construction obligations are conclusions, with physical premises only. -/
def OperatorSemanticsStatement : Prop :=
  ∀ (N : ℕ) (L : Operators.Length) (a : ℝ) (T : Operators.Temperature),
    0 < N → 0 < a → (Operators.torusAllowed N L a).Nonempty →
    Operators.torusLaw N L = Paths.torusLebesgue N L ∧
    (Operators.physicalSpace (Operators.torusFormDomain N L a) : Set (Operators.TorusL2 N L)) =
      Operators.torusPhysical N L a ∧
    ∀ ϑ : Operators.R3,
      Operators.IsClosedForm (Operators.torusFormDomain N L a) (Operators.twisted ϑ) ∧
      Operators.HasSelfAdjointOperator (Operators.torusFormDomain N L a)
        (Operators.twistedPair ϑ) ∧
      Operators.HasCompactResolvent (Operators.torusFormDomain N L a)
        (Operators.twistedPair ϑ) ∧
      Operators.finiteLevels Operators.scalar (Operators.torusFormDomain N L a)
        (Operators.twisted ϑ) ∧
      (∃ u, Operators.IsMinmaxEigenfamily (Operators.torusFormDomain N L a)
        (Operators.twisted ϑ) (Operators.twistedPair ϑ) u) ∧
      0 < Operators.torusPartition N L a T ϑ ∧ Operators.torusPartition N L a T ϑ ≠ ⊤

/-- C² free energy, path normalization, heat-mass equality and PC identity,
(`lem:id-blocks`, `prop:id-winding`), P:1436–1506. No analytic premise is taken. -/
def ResponseRegularityStatement : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (L : Operators.Length) (a : ℝ)
    (T : Operators.Temperature), 0 < a → (Operators.torusAllowed N L a).Nonempty →
    let β := duration T
    let μ := Paths.bose N L a β
    0 < Paths.partition N L a β ∧ Paths.partition N L a β ≠ ⊤ ∧
    IsProbabilityMeasure μ ∧ Measurable (Paths.winding N L) ∧
    MemLp (Paths.winding N L) 2 μ ∧ MemLp (firstWinding N L) 2 μ ∧
    Integrable (Paths.winding N L) μ ∧
    ContDiff ℝ 2 (Operators.torusFreeEnergy N L a T) ∧
    Operators.torusPartition N L a T 0 = Paths.partition N L a β ∧
    deriv (deriv (Operators.torusFreeEnergy N L a T)) 0 =
      T.val * Paths.variance μ (firstWinding N L) ∧
    Operators.superfluidFraction N hN L a T =
      T.val * L.val ^ 2 / (2 * (N : ℝ)) * Paths.variance μ (firstWinding N L) ∧
    0 ≤ Operators.superfluidFraction N hN L a T ∧
    Operators.superfluidFraction N hN L a T ≤ 1

/-- Theorem 1.5 finite bounds. The one size threshold precedes every T in the
unbounded high-temperature interval. Finite sequence prefixes may be infeasible. -/
def ThmMainNormalFiniteStatement : Prop :=
  ∀ (ε a ρ : ℝ), 0 < ε → ε ≤ 1 → 0 < a → 0 < ρ →
    ρ * a ^ 3 ≤ (ε / 100) ^ 3 → ∀ (N : ℕ → ℕ) (L : ℕ → Operators.Length),
    Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k : ℕ, L₀ ≤ (L k).val →
      0 < N k ∧ (Operators.torusAllowed (N k) (L k) a).Nonempty ∧
      ∀ T : Operators.Temperature, highTemperature ε ρ ≤ T.val →
        (∀ hN : 0 < N k, Operators.superfluidFraction (N k) hN (L k) a T ≤
          responseBound ε (L k).val T.val) ∧
        Paths.bose (N k) (L k) a (duration T) {s | Paths.winding (N k) (L k) s ≠ 0} ≤
          ENNReal.ofReal (windingProbabilityBound ε (L k).val T.val)

/-- Theorem 1.5: f_s tends to zero uniformly for every T ≥ T_hi. -/
def ThmMainNormalUniformResponseStatement : Prop :=
  ∀ (ε a ρ : ℝ), 0 < ε → ε ≤ 1 → 0 < a → 0 < ρ →
    ρ * a ^ 3 ≤ (ε / 100) ^ 3 → ∀ (N : ℕ → ℕ) (L : ℕ → Operators.Length),
    Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k : ℕ, L₀ ≤ (L k).val →
      0 < N k ∧ ∀ T : Operators.Temperature, highTemperature ε ρ ≤ T.val →
        ∀ hN : 0 < N k, |Operators.superfluidFraction (N k) hN (L k) a T| < δ

/-- Theorem 1.5: Var(W₁) tends to zero uniformly on the same unbounded interval. -/
def ThmMainNormalUniformVarianceStatement : Prop :=
  ∀ (ε a ρ : ℝ), 0 < ε → ε ≤ 1 → 0 < a → 0 < ρ →
    ρ * a ^ 3 ≤ (ε / 100) ^ 3 → ∀ (N : ℕ → ℕ) (L : ℕ → Operators.Length),
    Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k : ℕ, L₀ ≤ (L k).val →
      ∀ T : Operators.Temperature, highTemperature ε ρ ≤ T.val →
        MemLp (firstWinding (N k) (L k)) 2 (Paths.bose (N k) (L k) a (duration T)) ∧
        |Paths.variance (Paths.bose (N k) (L k) a (duration T))
          (firstWinding (N k) (L k))| < δ

/-- Theorem 1.5 (`thm:main-normal`), all finite and uniform clauses, P:596–601. -/
def ThmMainNormalStatement : Prop :=
  ThmMainNormalFiniteStatement ∧ ThmMainNormalUniformResponseStatement ∧
    ThmMainNormalUniformVarianceStatement

/-- Entry 2: concrete operator semantics, regularity/PC and the full normal theorem. -/
def NormalChallengeStatement : Prop :=
  OperatorSemanticsStatement ∧ ResponseRegularityStatement ∧ ThmMainNormalStatement

end SFLean.Full.Challenge.V2.Normal
