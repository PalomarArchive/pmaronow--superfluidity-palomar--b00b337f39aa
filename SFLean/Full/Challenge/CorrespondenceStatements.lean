module

public import SFLean.Full.Challenge.CorrespondenceWindingPaths
public import SFLean.Full.Challenge.CorrespondenceNormalPaths
public import SFLean.Full.Challenge.CorrespondenceNormalOperators

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Challenge.Correspondence.Winding

/-- Corollary 1.4: division by the positive square-root scale. -/
def scaledWinding (N : ℕ) (L : SFLean.Full.Defs.Paths.Length) (β : SFLean.Full.Defs.Paths.Duration) (ρ : ℝ)
    (s : SFLean.Full.Defs.Paths.Sample N L) : SFLean.Full.Defs.Paths.R3 :=
  (Real.sqrt (β.val * ρ * L.val))⁻¹ • SFLean.Full.Defs.Paths.winding N L s

/-- Ordinary weak convergence, tested against bounded continuous real functions. -/
def WeaklyConverges (μ : ℕ → Measure SFLean.Full.Defs.Paths.R3) (ν : Measure SFLean.Full.Defs.Paths.R3) : Prop :=
  ∀ f : BoundedContinuousFunction SFLean.Full.Defs.Paths.R3 ℝ,
    (∀ k, Integrable f (μ k)) ∧ Integrable f ν ∧
    Tendsto (fun k => ∫ x, f x ∂μ k) atTop (𝓝 (∫ x, f x ∂ν))

/-- The actual normalized finite-volume law and its observable are well defined. -/
def LawRegularityStatement : Prop :=
  ∀ (N : ℕ) (L : SFLean.Full.Defs.Paths.Length) (a : ℝ) (β : SFLean.Full.Defs.Paths.Duration),
    0 < N → 0 < a → (SFLean.Full.Defs.Paths.allowed N L a).Nonempty →
    0 < SFLean.Full.Defs.Paths.partition N L a β ∧ SFLean.Full.Defs.Paths.partition N L a β ≠ ⊤ ∧
    IsProbabilityMeasure (SFLean.Full.Defs.Paths.bose N L a β) ∧
    Measurable (SFLean.Full.Defs.Paths.winding N L) ∧
    MemLp (SFLean.Full.Defs.Paths.winding N L) 2 (SFLean.Full.Defs.Paths.bose N L a β) ∧
    Integrable (SFLean.Full.Defs.Paths.winding N L) (SFLean.Full.Defs.Paths.bose N L a β)

/-- Theorem 1.3 (`thm:main-winding`), P:578–583, with absolute convergence. -/
def ThmMainWindingStatement : Prop :=
  ∀ (N : ℕ) (L : SFLean.Full.Defs.Paths.Length) (a : ℝ) (β : SFLean.Full.Defs.Paths.Duration),
    0 < N → 0 < a → (SFLean.Full.Defs.Paths.allowed N L a).Nonempty → ∀ t : SFLean.Full.Defs.Paths.R3,
    Integrable (fun s => Real.exp (inner ℝ t (SFLean.Full.Defs.Paths.winding N L s)))
      (SFLean.Full.Defs.Paths.bose N L a β) ∧
    (∫ s, Real.exp (inner ℝ t (SFLean.Full.Defs.Paths.winding N L s)) ∂SFLean.Full.Defs.Paths.bose N L a β) ≤
      Real.exp (β.val * (N : ℝ) * ‖t‖ ^ 2 / L.val ^ 2)

/-- Corollary 1.4, upper MGF clause, P:588 and P:4040–4043.
This independent clause has no low-temperature or dilution restriction. -/
def CorMainWindingScalingMGFStatement : Prop :=
  ∀ (N : ℕ) (L : SFLean.Full.Defs.Paths.Length) (a : ℝ) (β : SFLean.Full.Defs.Paths.Duration) (ρ : ℝ),
    0 < N → 0 < a → 0 < ρ → (SFLean.Full.Defs.Paths.allowed N L a).Nonempty → ∀ t : SFLean.Full.Defs.Paths.R3,
    Integrable (fun s => Real.exp (inner ℝ t (scaledWinding N L β ρ s)))
      (SFLean.Full.Defs.Paths.bose N L a β) ∧
    (∫ s, Real.exp (inner ℝ t (scaledWinding N L β ρ s)) ∂SFLean.Full.Defs.Paths.bose N L a β) ≤
      Real.exp ((N : ℝ) * ‖t‖ ^ 2 / (ρ * L.val ^ 3))

/-- Corollary 1.4, uniform norm moments for every real p ≥ 1, P:588,4044–4049.
Only density convergence is required for this upper clause (F004). -/
def CorMainWindingScalingMomentsStatement : Prop :=
  ∀ (a ρ : ℝ) (β : SFLean.Full.Defs.Paths.Duration), 0 < a → 0 < ρ →
    ∀ (N : ℕ → ℕ) (L : ℕ → SFLean.Full.Defs.Paths.Length),
    (∀ k, 0 < N k) → (∀ k, (SFLean.Full.Defs.Paths.allowed (N k) (L k) a).Nonempty) →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      Integrable (fun s => Real.rpow ‖scaledWinding (N k) (L k) β ρ s‖ p)
        (SFLean.Full.Defs.Paths.bose (N k) (L k) a β) ∧
      (∫ s, Real.rpow ‖scaledWinding (N k) (L k) β ρ s‖ p
        ∂SFLean.Full.Defs.Paths.bose (N k) (L k) a β) ≤ C

/-- First and every cross-second moment pass to each subsequential weak limit,
as used at P:4050. The fourth-moment bound supplies uniform integrability. -/
def WeakMomentTransportStatement : Prop :=
  ∀ (a ρ : ℝ) (β : SFLean.Full.Defs.Paths.Duration), 0 < a → 0 < ρ →
    ∀ (N : ℕ → ℕ) (L : ℕ → SFLean.Full.Defs.Paths.Length),
    (∀ k, 0 < N k) → (∀ k, (SFLean.Full.Defs.Paths.allowed (N k) (L k) a).Nonempty) →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ ν : Measure SFLean.Full.Defs.Paths.R3,
    IsProbabilityMeasure ν →
    WeaklyConverges (fun k => (SFLean.Full.Defs.Paths.bose (N (φ k)) (L (φ k)) a β).map
      (scaledWinding (N (φ k)) (L (φ k)) β ρ)) ν →
    MemLp (fun x : SFLean.Full.Defs.Paths.R3 => x) 2 ν ∧
    (∀ i : Fin 3,
      (∀ k, Integrable (fun s => scaledWinding (N (φ k)) (L (φ k)) β ρ s i)
        (SFLean.Full.Defs.Paths.bose (N (φ k)) (L (φ k)) a β)) ∧
      Integrable (fun x : SFLean.Full.Defs.Paths.R3 => x i) ν ∧
      Tendsto (fun k => ∫ s, scaledWinding (N (φ k)) (L (φ k)) β ρ s i
        ∂SFLean.Full.Defs.Paths.bose (N (φ k)) (L (φ k)) a β) atTop (𝓝 (∫ x : SFLean.Full.Defs.Paths.R3, x i ∂ν))) ∧
    (∀ i j : Fin 3,
      (∀ k, Integrable (fun s =>
        scaledWinding (N (φ k)) (L (φ k)) β ρ s i *
          scaledWinding (N (φ k)) (L (φ k)) β ρ s j)
        (SFLean.Full.Defs.Paths.bose (N (φ k)) (L (φ k)) a β)) ∧
      Integrable (fun x : SFLean.Full.Defs.Paths.R3 => x i * x j) ν ∧
      Tendsto (fun k => ∫ s,
        scaledWinding (N (φ k)) (L (φ k)) β ρ s i *
          scaledWinding (N (φ k)) (L (φ k)) β ρ s j
        ∂SFLean.Full.Defs.Paths.bose (N (φ k)) (L (φ k)) a β)
        atTop (𝓝 (∫ x : SFLean.Full.Defs.Paths.R3, x i * x j ∂ν)))

/-- Upper weak-limit clause and zero mean, P:4050–4054; the lower bound is separate. -/
def CorMainWindingScalingWeakUpperStatement : Prop :=
  ∀ (a ρ : ℝ) (β : SFLean.Full.Defs.Paths.Duration), 0 < a → 0 < ρ →
    ∀ (N : ℕ → ℕ) (L : ℕ → SFLean.Full.Defs.Paths.Length),
    (∀ k, 0 < N k) → (∀ k, (SFLean.Full.Defs.Paths.allowed (N k) (L k) a).Nonempty) →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ ν : Measure SFLean.Full.Defs.Paths.R3,
    IsProbabilityMeasure ν →
    WeaklyConverges (fun k => (SFLean.Full.Defs.Paths.bose (N (φ k)) (L (φ k)) a β).map
      (scaledWinding (N (φ k)) (L (φ k)) β ρ)) ν →
    MemLp (fun x : SFLean.Full.Defs.Paths.R3 => x) 2 ν ∧ Integrable (fun x : SFLean.Full.Defs.Paths.R3 => x) ν ∧
    (∫ x : SFLean.Full.Defs.Paths.R3, x ∂ν) = 0 ∧
    ∀ u : SFLean.Full.Defs.Paths.R3, SFLean.Full.Defs.Paths.rayleigh (SFLean.Full.Defs.Paths.covariance ν (fun x => x)) u ≤ 2 * ‖u‖ ^ 2

/-- Entry 1: physical law, Theorem 1.3, and the upper Corollary 1.4 obligations. -/
def WindingChallengeStatement : Prop :=
  LawRegularityStatement ∧ ThmMainWindingStatement ∧
    CorMainWindingScalingMGFStatement ∧ CorMainWindingScalingMomentsStatement ∧
    WeakMomentTransportStatement ∧ CorMainWindingScalingWeakUpperStatement

theorem scaledWinding_eq :
    @SFLean.Full.Challenge.Winding.scaledWinding = @scaledWinding := rfl

theorem WeaklyConverges_eq :
    @SFLean.Full.Challenge.Winding.WeaklyConverges = @WeaklyConverges := rfl

theorem LawRegularityStatement_eq :
    @SFLean.Full.Challenge.Winding.LawRegularityStatement = @LawRegularityStatement := rfl

theorem ThmMainWindingStatement_eq :
    @SFLean.Full.Challenge.Winding.ThmMainWindingStatement = @ThmMainWindingStatement := rfl

theorem CorMainWindingScalingMGFStatement_eq :
    @SFLean.Full.Challenge.Winding.CorMainWindingScalingMGFStatement = @CorMainWindingScalingMGFStatement := rfl

theorem CorMainWindingScalingMomentsStatement_eq :
    @SFLean.Full.Challenge.Winding.CorMainWindingScalingMomentsStatement = @CorMainWindingScalingMomentsStatement := rfl

theorem WeakMomentTransportStatement_eq :
    @SFLean.Full.Challenge.Winding.WeakMomentTransportStatement = @WeakMomentTransportStatement := rfl

theorem CorMainWindingScalingWeakUpperStatement_eq :
    @SFLean.Full.Challenge.Winding.CorMainWindingScalingWeakUpperStatement = @CorMainWindingScalingWeakUpperStatement := rfl

theorem WindingChallengeStatement_eq :
    @SFLean.Full.Challenge.Winding.WindingChallengeStatement = @WindingChallengeStatement := rfl

end SFLean.Full.Challenge.Correspondence.Winding

namespace SFLean.Full.Challenge.Correspondence.Normal

/-- Positive inverse temperature, β = 1/T. -/
def duration (T : SFLean.Full.Operators.Temperature) : SFLean.Full.Defs.Paths.Duration :=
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
def firstWinding (N : ℕ) (L : SFLean.Full.Defs.Paths.Length) (s : SFLean.Full.Defs.Paths.Sample N L) : ℝ :=
  SFLean.Full.Defs.Paths.winding N L s 0

/-- Analytic construction obligations are conclusions, with physical premises only. -/
def OperatorSemanticsStatement : Prop :=
  ∀ (N : ℕ) (L : SFLean.Full.Operators.Length) (a : ℝ) (T : SFLean.Full.Operators.Temperature),
    0 < N → 0 < a → (SFLean.Full.Operators.torusAllowed N L a).Nonempty →
    SFLean.Full.Operators.torusLaw N L = SFLean.Full.Defs.Paths.torusLebesgue N L ∧
    (SFLean.Full.Operators.physicalSpace (SFLean.Full.Operators.torusFormDomain N L a) : Set (SFLean.Full.Operators.TorusL2 N L)) =
      SFLean.Full.Operators.torusPhysical N L a ∧
    ∀ ϑ : SFLean.Full.Operators.R3,
      SFLean.Full.Operators.IsClosedForm (SFLean.Full.Operators.torusFormDomain N L a) (SFLean.Full.Operators.twisted ϑ) ∧
      SFLean.Full.Operators.HasSelfAdjointOperator (SFLean.Full.Operators.torusFormDomain N L a)
        (SFLean.Full.Operators.twistedPair ϑ) ∧
      SFLean.Full.Operators.HasCompactResolvent (SFLean.Full.Operators.torusFormDomain N L a)
        (SFLean.Full.Operators.twistedPair ϑ) ∧
      SFLean.Full.Operators.finiteLevels SFLean.Full.Operators.scalar (SFLean.Full.Operators.torusFormDomain N L a)
        (SFLean.Full.Operators.twisted ϑ) ∧
      (∃ u, SFLean.Full.Operators.IsMinmaxEigenfamily (SFLean.Full.Operators.torusFormDomain N L a)
        (SFLean.Full.Operators.twisted ϑ) (SFLean.Full.Operators.twistedPair ϑ) u) ∧
      0 < SFLean.Full.Operators.torusPartition N L a T ϑ ∧ SFLean.Full.Operators.torusPartition N L a T ϑ ≠ ⊤

/-- C² free energy, path normalization, heat-mass equality and PC identity,
(`lem:id-blocks`, `prop:id-winding`), P:1436–1506. No analytic premise is taken. -/
def ResponseRegularityStatement : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (L : SFLean.Full.Operators.Length) (a : ℝ)
    (T : SFLean.Full.Operators.Temperature), 0 < a → (SFLean.Full.Operators.torusAllowed N L a).Nonempty →
    let β := duration T
    let μ := SFLean.Full.Defs.Paths.bose N L a β
    0 < SFLean.Full.Defs.Paths.partition N L a β ∧ SFLean.Full.Defs.Paths.partition N L a β ≠ ⊤ ∧
    IsProbabilityMeasure μ ∧ Measurable (SFLean.Full.Defs.Paths.winding N L) ∧
    MemLp (SFLean.Full.Defs.Paths.winding N L) 2 μ ∧ MemLp (firstWinding N L) 2 μ ∧
    Integrable (SFLean.Full.Defs.Paths.winding N L) μ ∧
    ContDiff ℝ 2 (SFLean.Full.Operators.torusFreeEnergy N L a T) ∧
    SFLean.Full.Operators.torusPartition N L a T 0 = SFLean.Full.Defs.Paths.partition N L a β ∧
    deriv (deriv (SFLean.Full.Operators.torusFreeEnergy N L a T)) 0 =
      T.val * SFLean.Full.Defs.Paths.variance μ (firstWinding N L) ∧
    SFLean.Full.Operators.superfluidFraction N hN L a T =
      T.val * L.val ^ 2 / (2 * (N : ℝ)) * SFLean.Full.Defs.Paths.variance μ (firstWinding N L) ∧
    0 ≤ SFLean.Full.Operators.superfluidFraction N hN L a T ∧
    SFLean.Full.Operators.superfluidFraction N hN L a T ≤ 1

/-- Theorem 1.5 finite bounds. The one size threshold precedes every T in the
unbounded high-temperature interval. Finite sequence prefixes may be infeasible. -/
def ThmMainNormalFiniteStatement : Prop :=
  ∀ (ε a ρ : ℝ), 0 < ε → ε ≤ 1 → 0 < a → 0 < ρ →
    ρ * a ^ 3 ≤ (ε / 100) ^ 3 → ∀ (N : ℕ → ℕ) (L : ℕ → SFLean.Full.Operators.Length),
    Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k : ℕ, L₀ ≤ (L k).val →
      0 < N k ∧ (SFLean.Full.Operators.torusAllowed (N k) (L k) a).Nonempty ∧
      ∀ T : SFLean.Full.Operators.Temperature, highTemperature ε ρ ≤ T.val →
        (∀ hN : 0 < N k, SFLean.Full.Operators.superfluidFraction (N k) hN (L k) a T ≤
          responseBound ε (L k).val T.val) ∧
        SFLean.Full.Defs.Paths.bose (N k) (L k) a (duration T) {s | SFLean.Full.Defs.Paths.winding (N k) (L k) s ≠ 0} ≤
          ENNReal.ofReal (windingProbabilityBound ε (L k).val T.val)

/-- Theorem 1.5: f_s tends to zero uniformly for every T ≥ T_hi. -/
def ThmMainNormalUniformResponseStatement : Prop :=
  ∀ (ε a ρ : ℝ), 0 < ε → ε ≤ 1 → 0 < a → 0 < ρ →
    ρ * a ^ 3 ≤ (ε / 100) ^ 3 → ∀ (N : ℕ → ℕ) (L : ℕ → SFLean.Full.Operators.Length),
    Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k : ℕ, L₀ ≤ (L k).val →
      0 < N k ∧ ∀ T : SFLean.Full.Operators.Temperature, highTemperature ε ρ ≤ T.val →
        ∀ hN : 0 < N k, |SFLean.Full.Operators.superfluidFraction (N k) hN (L k) a T| < δ

/-- Theorem 1.5: Var(W₁) tends to zero uniformly on the same unbounded interval. -/
def ThmMainNormalUniformVarianceStatement : Prop :=
  ∀ (ε a ρ : ℝ), 0 < ε → ε ≤ 1 → 0 < a → 0 < ρ →
    ρ * a ^ 3 ≤ (ε / 100) ^ 3 → ∀ (N : ℕ → ℕ) (L : ℕ → SFLean.Full.Operators.Length),
    Tendsto N atTop atTop → Tendsto (fun k => (L k).val) atTop atTop →
    Tendsto (fun k => (N k : ℝ) / (L k).val ^ 3) atTop (𝓝 ρ) →
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ k : ℕ, L₀ ≤ (L k).val →
      ∀ T : SFLean.Full.Operators.Temperature, highTemperature ε ρ ≤ T.val →
        MemLp (firstWinding (N k) (L k)) 2 (SFLean.Full.Defs.Paths.bose (N k) (L k) a (duration T)) ∧
        |SFLean.Full.Defs.Paths.variance (SFLean.Full.Defs.Paths.bose (N k) (L k) a (duration T))
          (firstWinding (N k) (L k))| < δ

/-- Theorem 1.5 (`thm:main-normal`), all finite and uniform clauses, P:596–601. -/
def ThmMainNormalStatement : Prop :=
  ThmMainNormalFiniteStatement ∧ ThmMainNormalUniformResponseStatement ∧
    ThmMainNormalUniformVarianceStatement

/-- Entry 2: concrete operator semantics, regularity/PC and the full normal theorem. -/
def NormalChallengeStatement : Prop :=
  OperatorSemanticsStatement ∧ ResponseRegularityStatement ∧ ThmMainNormalStatement

theorem duration_eq :
    @SFLean.Full.Challenge.Normal.duration = @duration := rfl

theorem highTemperature_eq :
    @SFLean.Full.Challenge.Normal.highTemperature = @highTemperature := rfl

theorem responseBound_eq :
    @SFLean.Full.Challenge.Normal.responseBound = @responseBound := rfl

theorem windingProbabilityBound_eq :
    @SFLean.Full.Challenge.Normal.windingProbabilityBound = @windingProbabilityBound := rfl

theorem firstWinding_eq :
    @SFLean.Full.Challenge.Normal.firstWinding = @firstWinding := rfl

theorem OperatorSemanticsStatement_eq :
    @SFLean.Full.Challenge.Normal.OperatorSemanticsStatement = @OperatorSemanticsStatement := rfl

theorem ResponseRegularityStatement_eq :
    @SFLean.Full.Challenge.Normal.ResponseRegularityStatement = @ResponseRegularityStatement := rfl

theorem ThmMainNormalFiniteStatement_eq :
    @SFLean.Full.Challenge.Normal.ThmMainNormalFiniteStatement = @ThmMainNormalFiniteStatement := rfl

theorem ThmMainNormalUniformResponseStatement_eq :
    @SFLean.Full.Challenge.Normal.ThmMainNormalUniformResponseStatement = @ThmMainNormalUniformResponseStatement := rfl

theorem ThmMainNormalUniformVarianceStatement_eq :
    @SFLean.Full.Challenge.Normal.ThmMainNormalUniformVarianceStatement = @ThmMainNormalUniformVarianceStatement := rfl

theorem ThmMainNormalStatement_eq :
    @SFLean.Full.Challenge.Normal.ThmMainNormalStatement = @ThmMainNormalStatement := rfl

theorem NormalChallengeStatement_eq :
    @SFLean.Full.Challenge.Normal.NormalChallengeStatement = @NormalChallengeStatement := rfl

end SFLean.Full.Challenge.Correspondence.Normal

namespace SFLean.Full.Challenge.Correspondence

/-- Assembles entry 1 from explicit campaign propositions, with no hidden inputs. -/
theorem winding_challenge_of_campaign
    (hLaw : Winding.LawRegularityStatement)
    (hMGF : Winding.ThmMainWindingStatement)
    (hScale : Winding.CorMainWindingScalingMGFStatement)
    (hMoments : Winding.CorMainWindingScalingMomentsStatement)
    (hTransport : Winding.WeakMomentTransportStatement)
    (hLimit : Winding.CorMainWindingScalingWeakUpperStatement) :
    SFLean.Full.Challenge.Winding.WindingChallengeStatement :=
  ⟨hLaw, hMGF, hScale, hMoments, hTransport, hLimit⟩

/-- Assembles entry 2 from explicit campaign propositions, with no hidden inputs. -/
theorem normal_challenge_of_campaign
    (hOperator : Normal.OperatorSemanticsStatement)
    (hResponse : Normal.ResponseRegularityStatement)
    (hFinite : Normal.ThmMainNormalFiniteStatement)
    (hUniformResponse : Normal.ThmMainNormalUniformResponseStatement)
    (hUniformVariance : Normal.ThmMainNormalUniformVarianceStatement) :
    SFLean.Full.Challenge.Normal.NormalChallengeStatement :=
  ⟨hOperator, hResponse, hFinite, hUniformResponse, hUniformVariance⟩

end SFLean.Full.Challenge.Correspondence
