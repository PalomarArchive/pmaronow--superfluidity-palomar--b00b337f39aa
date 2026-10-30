module

public import SFLean.Full.ThermalLocal.Trials

@[expose] public section

/-! Closed targets for local measurability, deterministic selection and bridge estimates. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

def VisitsClosedStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (c : Torus L) (i : Fin N),
    IsClosed {x : ConfigurationPath N L | visits L c i x}
def RegularMeasurableStatement : Prop :=
  ∀ (L : Length) (p : Parameters), GeometryConditions L p →
    MeasurableSet {x : C(Time, Torus L) | regular L p x}
def CloseCountMeasurableStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (s : ℝ) (c : Torus L),
    Measurable (fun X : Configuration N L => ((closeLabels L s c X).card : ℝ))
def CertificateMeasurableStatement : Prop :=
  ∀ (N K : ℕ) (L : Length) (p : Parameters), GeometryConditions L p →
    ∀ v : Fin 3 → Fin K, MeasurableSet {x : ConfigurationPath N L | certificate L p v x}
def EligibilityMeasurableStatement : Prop :=
  ∀ (N K : ℕ) (L : Length) (p : Parameters), GeometryConditions L p →
    ∀ (v : Fin 3 → Fin K) (i : Fin N),
      MeasurableSet {x : ConfigurationPath N L | eligible L p v i x}
def CertificateEligibleCountStatement : Prop :=
  ∀ (N K : ℕ) [Nontrivial (Fin N)] (L : Length) (p : Parameters),
    GeometryConditions L p → p.theta ≤ p.ell/6 →
    ∀ (v : Fin 3 → Fin K) (x : ConfigurationPath N L), certificate L p v x →
      p.ell*p.D/2 ≤ ((eligibleLabels L p v x).card : ℝ)
def CertificateStartBoundStatement : Prop :=
  ∀ (N K : ℕ) (L : Length) (p : Parameters) (v : Fin 3 → Fin K)
    (x : ConfigurationPath N L), certificate L p v x →
      ((starts L (cellCenter L v) (x zeroTime)).card : ℝ) ≤ p.H*p.D
def CertificateMonotoneStatement : Prop :=
  ∀ (N K : ℕ) (L : Length) (p : Parameters) (C : ℝ), p.Creg ≤ C →
    ∀ (v : Fin 3 → Fin K) (x : ConfigurationPath N L), certificate L p v x →
      certificate L {p with Creg := C} v x
def JointBoundMonotoneStatement : Prop :=
  ∀ (N K : ℕ) (L : Length) (p : Parameters) (C base : ℝ), p.Creg ≤ C →
    ∀ μ : Measure (ConfigurationPath N L), jointBound (K := K) L p μ base →
      jointBound (K := K) L {p with Creg := C} μ base
def CubicMeanIntegrableStatement : Prop :=
  Integrable (fun ω : Direction 1 → Noise => (1+12*wienerSize ω)^3) (independentNoise 1)
def ThresholdPositiveStatement : Prop := 1 < regularityThreshold
def SpatialConstantsInhabitedStatement : Prop :=
  ∃ α₀ ell theta b C : ℝ, SpatialConstants α₀ ell theta b C
def TrialLawProbabilityStatement : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ y z u : Point,
    IsProbabilityMeasure (trialLaw t y z u) ∧ IsProbabilityMeasure (referenceLaw t y z)
def TargetCellsStatement : Prop :=
  ∀ (c : Point) (j : Fin 7), MeasurableSet (targetCell c j) ∧
    coordinateLebesgue (targetCell c j) = 1 ∧
    ∀ u ∈ targetCell c j, ‖euclideanPoint (u-c)‖ ≤ 3
def TrialCutoffMeasurableStatement : Prop :=
  ∀ (p : Parameters) (c : Point), MeasurableSet (trialCutoff p c)
def SuccessMeasurableStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (p : Parameters) (c : Point)
    (x : ConfigurationPath N L) (i : Fin N), MeasurableSet (success L p c x i)

def usefulConclusion {N K : ℕ} (L : Length) (p : Parameters)
    (v : Fin 3 → Fin K) (c : Point) (x : ConfigurationPath N L) : Prop :=
  p.ell*p.D/2 ≤ ((eligibleLabels L p v x).card : ℝ) ∧
  (9/10:ℝ) * ((eligibleLabels L p v x).card : ℝ) ≤ ((usefulLabels L p v c x).card : ℝ) ∧
  9*p.ell*p.D/20 ≤ ((usefulLabels L p v c x).card : ℝ) ∧
  ((starts L (cellCenter L v) (x zeroTime)).card : ℝ) ≤ p.H*p.D

/-- H is fixed before the time threshold; the density threshold may depend on t. -/
def UsefulLabelsStatement : Prop :=
  ∀ ell b Alo A H C : ℝ, 0 < ell → 0 < b → 0 < Alo → 0 < A → 0 < H →
    regularityThreshold ≤ C →
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D α : ℝ, D₀ ≤ D → Alo ≤ α → α ≤ A →
    ∀ (N K : ℕ) [Nontrivial (Fin N)] (L : Length), 50 < L.val →
    ∀ theta : ℝ, theta ≤ ell/6 →
    let p : Parameters := ⟨D, α, t, b, C, ell, theta, H⟩
    ∀ (v : Fin 3 → Fin K) (c : Point), projectPoint L c = cellCenter L v →
    ∀ x : ConfigurationPath N L, certificate L p v x → usefulConclusion L p v c x

def singleError (p : Parameters) : ℝ :=
  p.t * radius p + radius p * p.D^(1/4:ℝ) / Real.sqrt (p.D⁻¹)
def CollisionNormalizationStatement : Prop :=
  ∀ p : Parameters, 0 < p.D → singleError p = p.α*(p.t/p.D+p.D^(-(1/4):ℝ))
def SingleTrialCollisionStatement : Prop :=
  ∀ b Alo A C : ℝ, 0 < b → 0 < Alo → 0 < A → regularityThreshold ≤ C →
    ∃ Q : ℝ, 0 < Q ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D α : ℝ, D₀ ≤ D → Alo ≤ α → α ≤ A →
    let p : Parameters := ⟨D, α, t, b, C, 0, 0, 0⟩
    ∀ (L : Length), 50 < L.val → ∀ (c y z : Point) (j : Fin 7),
    y ∈ targetCell c 0 → ‖euclideanPoint (z-c)‖ ≤ 3 →
    ∀ obstacle : C(Time, Torus L), regular L p obstacle →
    closeScale p < torusDistance L (projectPoint L y) (obstacle zeroTime) →
    closeScale p < torusDistance L (projectPoint L z) (obstacle oneTime) →
    (∫⁻ u in targetCell c j, trialLaw t y z u
      {f | f ∈ trialCutoff p c ∧ ∃ s : Time,
        torusDistance L (projectPoint L (f s)) (obstacle s) ≤ radius p} ∂coordinateLebesgue) ≤
      ENNReal.ofReal (Q * singleError p)
def SingleReferenceCollisionStatement : Prop :=
  ∀ b Alo A C : ℝ, 0 < b → 0 < Alo → 0 < A → regularityThreshold ≤ C →
    ∃ Q : ℝ, 0 < Q ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D α : ℝ, D₀ ≤ D → Alo ≤ α → α ≤ A →
    let p : Parameters := ⟨D, α, t, b, C, 0, 0, 0⟩
    ∀ (L : Length), 50 < L.val → ∀ c y z : Point,
    y ∈ targetCell c 0 → ‖euclideanPoint (z-c)‖ ≤ 3 →
    ∀ obstacle : C(Time, Torus L), regular L p obstacle →
    closeScale p < torusDistance L (projectPoint L y) (obstacle zeroTime) →
    closeScale p < torusDistance L (projectPoint L z) (obstacle oneTime) →
    referenceLaw t y z {f | f ∈ trialCutoff p c ∧ ∃ s : Time,
      torusDistance L (projectPoint L (f s)) (obstacle s) ≤ radius p} ≤
      ENNReal.ofReal (Q * singleError p)

def LocalPackageStatement : Prop :=
  CertificateMeasurableStatement ∧ EligibilityMeasurableStatement ∧
  CertificateEligibleCountStatement ∧ CertificateStartBoundStatement ∧
  JointBoundMonotoneStatement ∧ ThresholdPositiveStatement ∧
  SpatialConstantsInhabitedStatement ∧ UsefulLabelsStatement ∧
  SingleTrialCollisionStatement ∧ SingleReferenceCollisionStatement ∧ CollisionNormalizationStatement

end SFLean.Full.ThermalLocal
