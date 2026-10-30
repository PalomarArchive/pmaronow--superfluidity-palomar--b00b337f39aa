module

public import SFLean.Full.Area.PartitionNodes

@[expose] public section

/-! N6--N7: exact generator-Delta bridge constants and free short-time moments. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

def BridgeChordMomentsStatement : Prop :=
  ∀ (t : Duration) (X d : R3) (m : ℕ) (k : Fin (2^m)),
    MemLp (fun x => chord m x k) 2 (singleBridge t X (X+d)) ∧
    ∀ i j : Fin 3,
      (∫ x, chord m x k i * chord m x k j ∂singleBridge t X (X+d)) =
        (1/4 : ℝ)^m*d i*d j + 2*t.val*((1/2 : ℝ)^m-(1/4 : ℝ)^m)*delta i j

def BridgeIncrementMomentsStatement : Prop :=
  AreaMidpointStatement → AreaIncrementIdentityStatement → BridgeChordMomentsStatement →
  ∀ (t : Duration) (X d : R3) (m : ℕ),
    MemLp (areaIncrement m X) 2 (singleBridge t X (X+d)) ∧
    (∫ x, areaIncrement m X x ∂singleBridge t X (X+d)) = 0 ∧
    ∀ i j : Fin 3,
      (∫ x, areaIncrement m X x i * areaIncrement m X x j ∂singleBridge t X (X+d)) =
        bridgeIncrementCovariance t d m i j

def BridgeIncrementOrthogonalityStatement : Prop :=
  AreaMidpointStatement → AreaIncrementIdentityStatement → BridgeChordMomentsStatement →
  BridgeIncrementMomentsStatement →
  ∀ (t : Duration) (X d : R3) (l m : ℕ), l < m → ∀ i j : Fin 3,
    Integrable (fun x => areaIncrement l X x i * areaIncrement m X x j)
      (singleBridge t X (X+d)) ∧
    (∫ x, areaIncrement l X x i * areaIncrement m X x j ∂singleBridge t X (X+d)) = 0

def BridgeFiniteCovarianceStatement : Prop :=
  AreaMidpointStatement → AreaIncrementIdentityStatement → BridgeChordMomentsStatement →
  BridgeIncrementMomentsStatement → BridgeIncrementOrthogonalityStatement →
  ∀ (t : Duration) (X d : R3) (m : ℕ),
    MemLp (singleLeftSum m X) 2 (singleBridge t X (X+d)) ∧
    (∫ x, singleLeftSum m X x ∂singleBridge t X (X+d)) = 0 ∧
    ∀ i j : Fin 3,
      (∫ x, singleLeftSum m X x i * singleLeftSum m X x j ∂singleBridge t X (X+d)) =
        t.val^2*((1/3 : ℝ)-(1/2 : ℝ)^m+(2/3 : ℝ)*(1/4 : ℝ)^m)*delta i j +
          (t.val/6)*(1-(1/4 : ℝ)^m)*(‖d‖^2*delta i j-d i*d j)

def BridgeExactMomentsStatement : Prop :=
  ∀ (t : Duration) (X d : R3),
    MemLp (singleArea X) 2 (singleBridge t X (X+d)) ∧
    (∫ x, singleArea X x ∂singleBridge t X (X+d)) = 0 ∧
    ∀ i j : Fin 3,
      Integrable (fun x => singleArea X x i * singleArea X x j) (singleBridge t X (X+d)) ∧
      (∫ x, singleArea X x i * singleArea X x j ∂singleBridge t X (X+d)) =
        bridgeCovariance t d i j

def BridgeCovarianceMatrixStatement : Prop :=
  ∀ (t : Duration) (X d : R3),
    covariance (singleBridge t X (X+d)) (singleArea X) = bridgeCovariance t d

def BridgeMomentLimitStatement : Prop :=
  AreaBorelStatement → AreaMidpointStatement → AreaIncrementIdentityStatement →
  AreaIncrementBoundStatement → AreaConvergenceStatement →
  BridgeChordMomentsStatement → BridgeIncrementMomentsStatement →
  BridgeIncrementOrthogonalityStatement → BridgeFiniteCovarianceStatement →
  BridgeExactMomentsStatement

def BridgeReferenceMomentStatement : Prop :=
  ∀ (t : Duration) (X d a : R3), MemLp (singleArea a) 2 (singleBridge t X (X+d)) ∧
    Integrable (fun x => ‖singleArea a x‖^2) (singleBridge t X (X+d)) ∧
    (∫ x, singleArea a x ∂singleBridge t X (X+d)) = (1/2 : ℝ) • cross3 (X-a) d ∧
    (∫ x, ‖singleArea a x‖^2 ∂singleBridge t X (X+d)) =
      t.val^2+t.val*‖d‖^2/3+(1/4 : ℝ)*‖cross3 (X-a) d‖^2

def BridgeReferenceTransferStatement : Prop :=
  AlgebraPackageStatement → EuclideanEndpointStatement →
  AreaBorelStatement → AreaMidpointStatement → AreaIncrementIdentityStatement →
  AreaIncrementBoundStatement → AreaConvergenceStatement →
  BridgeExactMomentsStatement → BridgeReferenceMomentStatement

def BridgeEndpointBoundTransferStatement : Prop :=
  BridgeReferenceMomentStatement → AreaEndpointBoundStatement

/-- PAPER:4160, with the two perpendicular coordinates written explicitly. -/
def PaperBridgeMomentsStatement : Prop :=
  ∀ (t : Duration) (X d : R3),
    MemLp (fun x => singleArea X x 2) 2 (singleBridge t X (X+d)) ∧
    Integrable (fun x => (singleArea X x 2)^2) (singleBridge t X (X+d)) ∧
    (∫ x, singleArea X x 2 ∂singleBridge t X (X+d)) = 0 ∧
    (∫ x, (singleArea X x 2)^2 ∂singleBridge t X (X+d)) =
      t.val^2/3+t.val*perpendicularSquared d/6

def BridgeCoordinateProjectionStatement : Prop :=
  BridgeExactMomentsStatement → PaperBridgeMomentsStatement

def HeatDensityBoundStatement : Prop :=
  ∀ (t : Duration) (d : R3), 0 < heatDensity t d ∧
    heatDensity t d ≤ Real.rpow (4*Real.pi*t.val) (-3/2 : ℝ)

def ProbabilityCauchyStatement : Prop :=
  ∀ (μ : Measure Path), IsProbabilityMeasure μ → ∀ f : Path → ℝ,
    MemLp f 2 μ → Integrable (fun x => (f x)^2) μ ∧ Integrable (fun x => |f x|) μ ∧
      (∫ x, |f x| ∂μ) ≤ Real.sqrt (∫ x, (f x)^2 ∂μ)

def PaperBridgeL1Statement : Prop :=
  ∀ (t : Duration) (X d : R3) (R : ℝ), 0 ≤ R → ‖d‖ ≤ R →
    Integrable (fun x => |singleArea X x 2|) (unnormalizedBridge t X (X+d)) ∧
    (∫ x, |singleArea X x 2| ∂unnormalizedBridge t X (X+d)) ≤
      Real.rpow (4*Real.pi*t.val) (-3/2 : ℝ) *
        Real.sqrt (t.val^2/3+t.val*R^2/6)

def BridgeL1TransferStatement : Prop :=
  EuclideanEndpointStatement → HeatDensityBoundStatement → ProbabilityCauchyStatement →
  PaperBridgeMomentsStatement → PaperBridgeL1Statement

def FreeShortTimeStatement : Prop :=
  ∀ (t : Duration) (X : R3),
    MemLp (fun w => singleArea X (freePath t X w)) 2 wiener3 ∧
    (∫ w, singleArea X (freePath t X w) ∂wiener3) = 0 ∧
    Integrable (fun w => ‖singleArea X (freePath t X w)‖^2) wiener3 ∧
    (∫ w, ‖singleArea X (freePath t X w)‖^2 ∂wiener3) = 3*t.val^2 ∧
    ∀ g : R3 → ℝ, Measurable g → MemLp (fun w => g (w oneTime)) 2 wiener3 →
      Integrable (fun w => g (w oneTime) • singleArea X (freePath t X w)) wiener3 ∧
      (∫ w, g (w oneTime) • singleArea X (freePath t X w) ∂wiener3) = 0

def FreeMomentTransferStatement : Prop :=
  AlgebraPackageStatement → WienerConvergenceStatement → WienerExactMomentsStatement →
  (∀ g : R3 → ℝ, Measurable g → MemLp (fun w => g (w oneTime)) 2 wiener3 →
    Integrable (fun w => g (w oneTime) • singleArea 0 w) wiener3 ∧
      (∫ w, g (w oneTime) • singleArea 0 w ∂wiener3) = 0) → FreeShortTimeStatement

def FreeMagneticSplitStatement : Prop :=
  ∀ (t : Duration) (X a ω : R3), ∀ᵐ w ∂wiener3,
    inner ℝ ω (singleArea a (freePath t X w)) =
      inner ℝ ((1/2 : ℝ) • cross3 ω (X-a)) (freePath t X w oneTime-X) +
        inner ℝ ω (singleArea X (freePath t X w))

def FreeSplitTransferStatement : Prop :=
  AlgebraPackageStatement → WienerConvergenceStatement → FreeMagneticSplitStatement

end SFLean.Full.Area
