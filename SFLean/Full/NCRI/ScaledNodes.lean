module

public import SFLean.Full.NCRI.MarkedData
public import SFLean.Full.NCRI.PhysicalNodes
public import SFLean.Full.NCRI.Choices

@[expose] public section

/-! The container realization node and the scaled coordinate target, P:4322–4373. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

def volumeConditions (Ω : Set R3) (R : ℝ) (δ : Duration) (H₀ : ℕ) (K : LatticeScale) : Prop :=
  shapeScale Ω ≤ (K.val : ℝ) ∧ 64 ≤ R*K.val ∧ H₀ ≤ height R K.val ∧
    128 ≤ height R K.val ∧
    62000*areaError δ.val (lowerRowMass (δ.val/2)) ≤ ((height R K.val/64 : ℕ) : ℝ)
def scaledConditions (s : Spatial) (Ω : Set R3) (N : ℕ) (K : LatticeScale)
    (α : ℝ) (T : Temperature) (δ : Duration) (Dmin : ℝ) : Prop :=
  1 ≤ N ∧ α ∈ Icc (s.alpha0/2) (2*s.alpha0) ∧ Dmin ≤ density Ω N (latticeLength K) ∧
    T.val ≤ s.alpha0/(16*Real.log (density Ω N (latticeLength K))) ∧
    δ.val < T.val⁻¹ ∧ (configuration Ω N (latticeLength K) (α/density Ω N (latticeLength K))).Nonempty

/-- One concrete integration node for the container versions of Chapters 6–9.
Its output records every analytic law required below, separately from the supply input.
-/
def ContainerConstructionStatement (s : Spatial) : Prop :=
  bridgeSpatial s → Local.PackageStatement → AreaRoutingStatement → AreaRouteDictionaryStatement →
  ScaleThresholdStatement →
  VolumeStatement → ShapeScaleStatement → ShapeRotationStatement →
  HeightBoundsStatement → NearestCornerStatement → CubeRadiusStatement → CubeDepthStatement →
  PackingStatement → NormalizerStatement → SlabL2Statement →
  SingleCollisionStatement → DeterministicSupplyStatement s → ContainerJointSupplyStatement s →
  ∃ δ : Duration, δ.val ≤ 2 ∧ ∃ Dmin : ℝ, 2 < Dmin ∧
    s.alpha0/(16*Real.log Dmin) ≤ 1/4 ∧ ∃ Csharp : ℝ, 0 < Csharp ∧ ∃ H₀ : ℕ,
    ∀ (Ω : Set R3), geometric Ω → ∀ (x : R3) (R : ℝ), 0 < R →
    Metric.closedBall x (2*R) ⊆ Ω → ∀ K : LatticeScale,
    volumeConditions Ω R δ H₀ K → ∀ (N : ℕ) (α : ℝ) (T : Temperature),
    scaledConditions s Ω N K α T δ Dmin → ∃ W : MarkedSlab N,
    markedPhysical W Ω (latticeLength K) (α/density Ω N (latticeLength K)) T δ ∧
    markedInput W (height R K.val) (density Ω N (latticeLength K)) Csharp ∧
    markedRouteBounds W (height R K.val) ∧
    rowRegular W.sourceRows false δ (lowerRowMass (δ.val/2)) ∧
    rowRegular W.targetRows true δ (lowerRowMass (δ.val/2)) ∧
    rowIdentity W.moves W.sourceRows false ∧ rowIdentity W.moves W.targetRows true

/-- Pointwise realization after all choices are fixed; all local laws are separately named. -/
def ContainerModelBridgeStatement (s : Spatial) : Prop :=
  Local.PackageStatement → AreaRouteDictionaryStatement → VolumeStatement →
  ShapeScaleStatement → ShapeRotationStatement → HeightBoundsStatement → NearestCornerStatement →
  CubeRadiusStatement → CubeDepthStatement → PackingStatement → NormalizerStatement → SlabL2Statement →
  ∀ c : Choices, prepared s c →
  ∀ (Ω : Set R3), geometric Ω → ∀ (x : R3) (R : ℝ), 0 < R →
  Metric.closedBall x (2*R) ⊆ Ω → ∀ K : LatticeScale,
  volumeConditions Ω R (choiceDuration c) c.H0 K → ∀ (N : ℕ) (α : ℝ) (T : Temperature),
  scaledConditions s Ω N K α T (choiceDuration c) c.Dmin → ∃ W : MarkedSlab N,
  markedPhysical W Ω (latticeLength K) (α/density Ω N (latticeLength K)) T (choiceDuration c) ∧
  markedInput W (height R K.val) (density Ω N (latticeLength K)) (comparisonConstant c.toGroupChoice) ∧
  markedRouteBounds W (height R K.val) ∧
  rowRegular W.sourceRows false (choiceDuration c) (lowerRowMass c.t.val) ∧
  rowRegular W.targetRows true (choiceDuration c) (lowerRowMass c.t.val) ∧
  rowIdentity W.moves W.sourceRows false ∧ rowIdentity W.moves W.targetRows true

def ScaledCoordinateStatement (s : Spatial) (δ : Duration) (Dmin Csharp : ℝ) (H₀ : ℕ) : Prop :=
  ∀ (Ω : Set R3), geometric Ω → ∀ (x : R3) (R : ℝ), 0 < R →
    Metric.closedBall x (2*R) ⊆ Ω → ∀ K : LatticeScale,
    volumeConditions Ω R δ H₀ K → ∀ (N : ℕ) (α : ℝ) (T : Temperature),
    scaledConditions s Ω N K α T δ Dmin →
    containerConstant R Csharp δ.val * density Ω N (latticeLength K) ^ (1/4 : ℝ) *
      T.val⁻¹*(K.val : ℝ)^5 ≤
        directionalVariance Ω N (latticeLength K) (α/density Ω N (latticeLength K)) T e3

def CommonThresholdStatement : Prop :=
  ShapeRotationStatement → HeightBoundsStatement →
  ∀ (Ω : Set R3) (R : ℝ) (δ : Duration) (H₀ : ℕ), geometric Ω → 0 < R →
    ∃ K₀ : ℕ, 8 ≤ K₀ ∧ ∀ K : LatticeScale, K₀ ≤ K.val →
      ∀ Q : Rotation, volumeConditions (rotate Q Ω) R δ H₀ K

end SFLean.Full.NCRI
