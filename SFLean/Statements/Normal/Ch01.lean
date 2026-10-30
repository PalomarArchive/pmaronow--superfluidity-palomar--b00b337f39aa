module

public import SFLean.Statements.Normal.Model
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Main targets from Chapter 1, edaf382. Corollary 1.4 has a literal and a thermodynamic reading.
The latter adds the sequence limits explicitly used at 09-proof-stiffness:224.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace SFLean.Normal

/-- Equation (1.15) (`eq:intro-normal`): response majorant for positive L,T,ε. -/
def normalFsBound (ε L T : ℝ) : ℝ :=
  57 * (L ^ 2 * T / (4 * Real.pi)) ^ (3 / 4 : ℝ) *
    Real.exp (-(L / 4) * Real.sqrt (T * Real.log (1 + ε)))
/-- Theorem 1.5 (`thm:main-normal`): nonzero-winding probability majorant. -/
def normalProbBound (ε L T : ℝ) : ℝ :=
  190 * (L ^ 2 * T / (4 * Real.pi)) ^ (3 / 2 : ℝ) *
    Real.exp (-(L / 2) * Real.sqrt (T * Real.log (1 + ε)))

/-- Theorem 1.5 (`thm:main-normal`), finite-box estimates: L₀ is chosen before T. -/
def MainNormalBounds (G : TorusGas) (ε a ρ : ℝ) (N : ℕ → ℕ) (L : ℕ → ℝ) : Prop :=
  ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k, L₀ ≤ L k → ∀ T, tHi ε ρ ≤ T →
    Std G (N k) (L k) a T⁻¹ ∧
    MemLp (W1 G (N k) (L k) a T⁻¹) 2 (G.μ (N k) (L k) a T⁻¹) ∧
    G.fs (N k) (L k) a T ≤ normalFsBound ε (L k) T ∧
    (G.μ (N k) (L k) a T⁻¹).real {ω | G.W (N k) (L k) a T⁻¹ ω ≠ 0} ≤
      normalProbBound ε (L k) T

/-- Theorem 1.5 (`thm:main-normal`), uniform response and variance convergence. -/
def MainNormalUniform (G : TorusGas) (ε a ρ : ℝ) (N : ℕ → ℕ) (L : ℕ → ℝ) : Prop :=
  TendstoUniformlyOn (fun k T => G.fs (N k) (L k) a T) (fun _ => 0) atTop (Ici (tHi ε ρ)) ∧
  TendstoUniformlyOn (fun k T => variance (W1 G (N k) (L k) a T⁻¹)
    (G.μ (N k) (L k) a T⁻¹)) (fun _ => 0) atTop (Ici (tHi ε ρ))

/-- Theorem 1.5 (`thm:main-normal`), hypotheses on ε,a,ρ, and the thermodynamic sequence. -/
def NormalRegime (ε a ρ : ℝ) (N : ℕ → ℕ) (L : ℕ → ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ 0 < a ∧ 0 < ρ ∧ ρ * a ^ 3 ≤ (ε / 100) ^ 3 ∧
  Tendsto N atTop atTop ∧ Tendsto L atTop atTop ∧
  Tendsto (fun k => rhoL (N k) (L k)) atTop (𝓝 ρ)

/-- Theorem 1.5 (`thm:main-normal`), as printed, including both uniform limits. -/
def ThmMainNormalStatement (G : TorusGas) : Prop :=
  ∀ ε a ρ N L, NormalRegime ε a ρ N L →
    MainNormalBounds G ε a ρ N L ∧ MainNormalUniform G ε a ρ N L

/-- Corollary 1.4 (`cor:main-winding-scaling`), scaled MGF and bounded p-moments along a sequence.
Reading: the supremum is expressed by a finite real majorant C; moments are nonnegative integrals. -/
def WindingScalingUpper (G : TorusGas) (a ρ T : ℝ) (N : ℕ → ℕ) (L : ℕ → ℝ) : Prop :=
  (∀ k, ∀ t : R3,
    Integrable (fun ω => Real.exp (rdot t (scaledWind G (N k) (L k) a T⁻¹ ρ ω)))
      (G.μ (N k) (L k) a T⁻¹) ∧
    ∫⁻ ω, ENNReal.ofReal (Real.exp (rdot t (scaledWind G (N k) (L k) a T⁻¹ ρ ω)))
      ∂(G.μ (N k) (L k) a T⁻¹) ≤
      ENNReal.ofReal (Real.exp ((N k : ℝ) * sqNorm t / (ρ * L k ^ 3)))) ∧
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
    ∫⁻ ω, ENNReal.ofReal (‖scaledWind G (N k) (L k) a T⁻¹ ρ ω‖ ^ p)
      ∂(G.μ (N k) (L k) a T⁻¹) ≤ ENNReal.ofReal C

/-- Corollary 1.4 proof (`cor:main-winding-scaling`), explicit uniform norm-moment constant
3^p p (4λρ)^(p/2) Gamma(p/2), at every element of a sequence with ρL ≤ λρ ρ. -/
def WindingScalingMomentBoundStatement (G : TorusGas) : Prop :=
  ∀ a ρ T : ℝ, 0 < a → 0 < ρ → 0 < T → ∀ (N : ℕ → ℕ) (L : ℕ → ℝ),
    (∀ k, Std G (N k) (L k) a T⁻¹) → ∀ densityRatio : ℝ, 0 < densityRatio →
    (∀ k, rhoL (N k) (L k) ≤ densityRatio * ρ) → ∀ p : ℝ, 1 ≤ p → ∀ k,
    ∫⁻ ω, ENNReal.ofReal (‖scaledWind G (N k) (L k) a T⁻¹ ρ ω‖ ^ p)
      ∂(G.μ (N k) (L k) a T⁻¹) ≤
      ENNReal.ofReal ((3 : ℝ) ^ p * p * (4 * densityRatio) ^ (p / 2) * Real.Gamma (p / 2))

/-- Corollary 1.4 (`cor:main-winding-scaling`), centered limit with two-sided covariance.
Reading: integrability of coordinates and products is part of the conclusion; Loewner order
is the quadratic-form inequality, and the zero mean identifies covariance with second moments. -/
def WindingLimitHolds (c1 a ρ : ℝ) {Ω' : Type} [MeasurableSpace Ω']
    (ν : Measure Ω') (Winf : Ω' → R3) : Prop :=
  (∀ i, Integrable (fun ω => Winf ω i) ν ∧ ∫ ω, Winf ω i ∂ν = 0) ∧
  (∀ i j, Integrable (fun ω => Winf ω i * Winf ω j) ν) ∧
  ∀ u : R3,
    2 * c1 * (ρ * a ^ 3) ^ (3 / 8 : ℝ) * sqNorm u ≤
      ∑ i, ∑ j, u i * u j * ∫ ω, Winf ω i * Winf ω j ∂ν ∧
    ∑ i, ∑ j, u i * u j * ∫ ω, Winf ω i * Winf ω j ∂ν ≤ 2 * sqNorm u

/-- Corollary 1.4 (`cor:main-winding-scaling`), all subsequential distributional limits.
The probability witnesses are quantified explicitly so this contract is independent of imports. -/
def WindingScalingLimits (G : TorusGas) (c1 a ρ T : ℝ) (N : ℕ → ℕ) (L : ℕ → ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ {Ω' : Type} [MeasurableSpace Ω']
    (ν : Measure Ω') [IsProbabilityMeasure ν] (Winf : Ω' → R3),
    ∀ [hprob : ∀ k, IsProbabilityMeasure (G.μ (N (φ k)) (L (φ k)) a T⁻¹)],
    TendstoInDistribution (fun k => scaledWind G (N (φ k)) (L (φ k)) a T⁻¹ ρ)
      atTop Winf (fun k => G.μ (N (φ k)) (L (φ k)) a T⁻¹) ν → WindingLimitHolds c1 a ρ ν Winf

/-- Corollary 1.4 (`cor:main-winding-scaling`): low-temperature hypotheses inherited from 1.1.
Reading: α0 at least two, κT=1/16, and dRho>1 express the introductory temperature convention. -/
def WindingScalingRegime (c0 κT α0 a ρ T : ℝ) : Prop :=
  0 < a ∧ 0 < ρ ∧ ρ * a ^ 3 ≤ c0 ∧ 2 ≤ α0 ∧ κT = 1 / 16 ∧
    1 < dRho α0 a ρ ∧ 0 < T ∧ T < Tstar κT α0 a ρ

/-- Corollary 1.4 (`cor:main-winding-scaling`), literal sequence clause as printed.
Reading: only density convergence is required here. The missing size limits are flagged in the report. -/
def CorMainWindingScalingStatement (G : TorusGas) (c0 c1 κT α0 : ℝ) : Prop :=
  ∀ a ρ T, WindingScalingRegime c0 κT α0 a ρ T → ∀ N L,
    (∀ k, Std G (N k) (L k) a T⁻¹) →
    Tendsto (fun k => rhoL (N k) (L k)) atTop (𝓝 ρ) →
    WindingScalingUpper G a ρ T N L ∧ WindingScalingLimits G c1 a ρ T N L

/-- Corollary 1.4 (`cor:main-winding-scaling`), thermodynamic variant V2.
Reading: N and L tending to infinity are explicit, as in the first sentence of §10.6's proof. -/
def CorMainWindingScalingStatementV2 (G : TorusGas) (c0 c1 κT α0 : ℝ) : Prop :=
  ∀ a ρ T, WindingScalingRegime c0 κT α0 a ρ T → ∀ N L,
    (∀ k, Std G (N k) (L k) a T⁻¹) → Tendsto N atTop atTop → Tendsto L atTop atTop →
    Tendsto (fun k => rhoL (N k) (L k)) atTop (𝓝 ρ) →
    WindingScalingUpper G a ρ T N L ∧ WindingScalingLimits G c1 a ρ T N L

end SFLean.Normal
