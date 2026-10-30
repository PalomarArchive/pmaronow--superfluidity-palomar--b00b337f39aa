module

public import SFLean.Full.Area.MomentNodes

@[expose] public section

/-! Orthogonal coefficient invariance and the concrete container rotation law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

def GaussianVectorProjectionStatement : Prop :=
  ∀ v : R3, ProbabilityTheory.HasLaw (fun z : R3 => inner ℝ v z)
    (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖v‖^2))) standardVectorLaw

def GaussianVectorRotationTransferStatement : Prop :=
  GaussianVectorProjectionStatement →
    ∀ Q : Orthogonal, MeasurePreserving Q standardVectorLaw standardVectorLaw

def GaussianVectorRotationStatement : Prop :=
  ∀ Q : Orthogonal, MeasurePreserving Q standardVectorLaw standardVectorLaw

def CoefficientRotationStatement : Prop :=
  GaussianVectorRotationStatement → ∀ Q : Orthogonal,
    MeasurePreserving (rotateNoise Q) noise3Law noise3Law

def SeriesRotationStatement : Prop :=
  GaussianSeriesStatement → ∀ Q : Orthogonal, ∀ᵐ ξ ∂noise3Law,
    seriesPath (rotateNoise Q ξ) = rotatePath Q (seriesPath ξ)

def WienerRotationStatement : Prop :=
  ∀ Q : Orthogonal, MeasurePreserving (rotatePath Q) wiener3 wiener3

def WienerRotationTransferStatement : Prop :=
  GaussianVectorRotationStatement → CoefficientRotationStatement →
  SeriesRotationStatement → GaussianSeriesStatement → WienerRotationStatement

def BridgeRotationStatement : Prop :=
  ∀ (Q : Orthogonal) (t : Duration) (X Y : R3),
    MeasurePreserving (rotatePath Q) (singleBridge t X Y) (singleBridge t (Q X) (Q Y))

def BridgeRotationTransferStatement : Prop :=
  WienerRotationStatement → BridgeLawRepresentationStatement → BridgeRotationStatement

def ConfigurationRotationGeometryStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (Q : Orthogonal), IsOpen Ω →
    MeasurePreserving (rotateConfiguration N Q) (configurationLebesgue N)
      (configurationLebesgue N) ∧
    (rotateConfiguration N Q '' containerAllowed N L a Ω =
      containerAllowed N L a (rotatedContainer Q Ω)) ∧
    ∀ x : ContainerPath N, rotateContainerPath N Q x ∈
      containerSurvives N L a (rotatedContainer Q Ω) ↔ x ∈ containerSurvives N L a Ω

def ProductBridgeRotationStatement : Prop :=
  BridgeRotationStatement →
  ∀ (N : ℕ) (Q : Orthogonal) (t : Duration) (X Y : Start N),
    MeasurePreserving (rotateContainerPath N Q) (euclideanBridge N t X Y)
      (euclideanBridge N t (rotateConfiguration N Q X) (rotateConfiguration N Q Y))

def RawContainerRotationStatement : Prop :=
  ConfigurationRotationGeometryStatement → ProductBridgeRotationStatement →
  BridgeRotationStatement → EuclideanKernelMeasurableStatement → DomainMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (t : Duration) (Q : Orthogonal),
    IsOpen Ω → MeasurePreserving (rotateSample N Q) (rawContainerBose N L a Ω t)
      (rawContainerBose N L a (rotatedContainer Q Ω) t)

def NormalizedContainerRotationStatement : Prop :=
  RawContainerRotationStatement → ConfigurationRotationGeometryStatement →
  ProductBridgeRotationStatement → BridgeRotationStatement →
  EuclideanKernelMeasurableStatement → DomainMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (t : Duration) (Q : Orthogonal),
    IsOpen Ω →
    containerPartition N L a (rotatedContainer Q Ω) t = containerPartition N L a Ω t ∧
    MeasurePreserving (rotateSample N Q) (containerBose N L a Ω t)
      (containerBose N L a (rotatedContainer Q Ω) t)

def ConfigurationAreaRotationStatement : Prop :=
  AlgebraPackageStatement → ∀ (N : ℕ) (Q : Orthogonal) (a : R3) (s : ContainerSample N),
    area N (Q a) (rotateSample N Q s) = determinant Q • Q (area N a s)

def CovarianceRotationTransferStatement : Prop :=
  ∀ (N : ℕ) (Q : Orthogonal), determinant Q = 1 →
    ∀ (μ ν : Measure (ContainerSample N)) (a b : R3),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      MeasurePreserving (rotateSample N Q) μ ν →
      MemLp (area N a) 2 μ →
      (∀ᵐ s ∂μ, area N b (rotateSample N Q s) = Q (area N a s)) →
      covariance ν (area N b) = conjugateCovariance Q (covariance μ (area N a)) ∧
      ∀ n : R3, variance μ (directionalArea N a n) = variance ν (directionalArea N b (Q n))

def ContainerRotationStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (t : Duration) (x₀ : R3) (Q : Orthogonal),
    1 ≤ N → 0 < a → IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
    (containerAllowed N L a Ω).Nonempty → determinant Q = 1 →
    containerPartition N L a (rotatedContainer Q Ω) t = containerPartition N L a Ω t ∧
    MeasurePreserving (rotateSample N Q) (containerBose N L a Ω t)
      (containerBose N L a (rotatedContainer Q Ω) t) ∧
    (∀ᵐ s ∂containerBose N L a Ω t,
      area N x₀ (rotateSample N Q s) = Q (area N x₀ s)) ∧
    covariance (containerBose N L a (rotatedContainer Q Ω) t) (area N x₀) =
      conjugateCovariance Q (covariance (containerBose N L a Ω t) (area N x₀)) ∧
    ∀ n : R3, ‖n‖ = 1 →
      variance (containerBose N L a Ω t) (directionalArea N x₀ n) =
        variance (containerBose N L a (rotatedContainer Q Ω) t) (directionalArea N x₀ (Q n))

def ContainerRotationAssemblyStatement : Prop :=
  AlgebraPackageStatement → ContainerPathPackageStatement →
  ConfigurationRotationGeometryStatement → RawContainerRotationStatement →
  NormalizedContainerRotationStatement → ProductBridgeRotationStatement →
  BridgeRotationStatement → EuclideanKernelMeasurableStatement → DomainMeasurableStatement →
  ConfigurationAreaRotationStatement → CovarianceRotationTransferStatement → ContainerRotationStatement

end SFLean.Full.Area
