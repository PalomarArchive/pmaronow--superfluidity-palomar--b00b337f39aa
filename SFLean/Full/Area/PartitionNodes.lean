module

public import SFLean.Full.Area.SeriesNodes

@[expose] public section

/-! N4--N5: arbitrary deterministic cuts, and an event uniform in endpoints.
The event may depend on the chosen finite time partition, never on endpoints,
duration, or reference point.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

def PartitionRefinementEnergyStatement : Prop :=
  ∀ (n m : ℕ) (p : Fin (n+1) → Time) (q : Fin (m+1) → Time),
    validPartition p → validPartition q → refines p q →
    MemLp (fun w => partitionSum q 0 w-partitionSum p 0 w) 2 wiener3 ∧
    (∫ w, ‖partitionSum q 0 w-partitionSum p 0 w‖^2 ∂wiener3) ≤ (3/2 : ℝ)*partitionMesh p

def PartitionMergeStatement : Prop :=
  ∀ (n m : ℕ) (p : Fin (n+1) → Time) (q : Fin (m+1) → Time),
    validPartition p → validPartition q →
    ∃ (r : ℕ) (s : Fin (r+1) → Time), validPartition s ∧ refines p s ∧ refines q s ∧
      partitionMesh s ≤ min (partitionMesh p) (partitionMesh q)

def PartitionIndependenceStatement : Prop :=
  ∀ (n : ℕ → ℕ) (p : (l : ℕ) → Fin (n l+1) → Time),
    (∀ l, validPartition (p l)) → Tendsto (fun l => partitionMesh (p l)) atTop (𝓝 0) →
    Tendsto (fun l => eLpNorm (fun w => partitionSum (p l) 0 w-singleArea 0 w) 2 wiener3)
      atTop (𝓝 0)

def PartitionComparisonStatement : Prop :=
  PartitionRefinementEnergyStatement → PartitionMergeStatement →
  WienerConvergenceStatement → DyadicPolygonStatement → PartitionIndependenceStatement

def SegmentWienerLawStatement : Prop :=
  ∀ u v : Time, u.val < v.val →
    MeasurePreserving (normalizedSegment u v) wiener3 wiener3

def WienerCutConvergenceStatement : Prop :=
  AlgebraPackageStatement → WienerConvergenceStatement → SegmentWienerLawStatement →
  ∀ (n : ℕ) (p : Fin (n+1) → Time), validPartition p →
    ∀ᵐ w ∂wiener3, ∀ (a : R3) (k : Fin n),
      converges a (segment (p k.castSucc) (p k.succ) w)

def WienerAdditivityStatement : Prop :=
  PartitionIndependenceStatement → WienerCutConvergenceStatement →
  AlgebraPackageStatement → WienerConvergenceStatement → SegmentWienerLawStatement →
  PolygonConcatenationStatement →
  ∀ (n : ℕ) (p : Fin (n+1) → Time), validPartition p →
    ∀ᵐ w ∂wiener3, ∀ a : R3, singleArea a w = pieceArea p a w

def trapezoidAverage (m : ℕ) (w : Path) : R3 :=
  ((2 : ℝ)^m)⁻¹ • ∑ k : Fin (2^m),
    (1/2 : ℝ) • (w (meshTime m k.val)+w (meshTime m (k.val+1)))
def finiteBridgeCorrection (m : ℕ) (t : Duration) (X Y a : R3) (w : Path) : R3 :=
  (1/2 : ℝ) • cross3 (X-a) (Y-X) +
    Real.sqrt (2*t.val) • cross3 (trapezoidAverage m w)
      (Y-X-Real.sqrt (2*t.val) • w oneTime) +
    (Real.sqrt (2*t.val)/2) • cross3 (Y-X) (w oneTime)

def BridgeFiniteCorrectionStatement : Prop :=
  ∀ (w : Path), w zeroTime = 0 → ∀ (m : ℕ) (t : Duration) (X Y a : R3),
    singleLeftSum m a (bridgePath t X Y w) - (2*t.val) • singleLeftSum m 0 w =
      finiteBridgeCorrection m t X Y a w

def partitionAverage {n : ℕ} (p : Fin (n+1) → Time) (w : Path) : R3 :=
  ∑ k : Fin n, (((p k.succ).val-(p k.castSucc).val)/2) •
    (w (p k.castSucc)+w (p k.succ))
def finitePartitionBridgeCorrection {n : ℕ} (p : Fin (n+1) → Time)
    (t : Duration) (X Y a : R3) (w : Path) : R3 :=
  (1/2 : ℝ) • cross3 (X-a) (Y-X) +
    Real.sqrt (2*t.val) • cross3 (partitionAverage p w)
      (Y-X-Real.sqrt (2*t.val) • w oneTime) +
    (Real.sqrt (2*t.val)/2) • cross3 (Y-X) (w oneTime)

def PartitionBridgeCorrectionStatement : Prop :=
  ∀ w : Path, w zeroTime = 0 → ∀ (n : ℕ) (p : Fin (n+1) → Time), validPartition p →
    ∀ (t : Duration) (X Y a : R3),
      partitionSum p a (bridgePath t X Y w)-(2*t.val) • partitionSum p 0 w =
        finitePartitionBridgeCorrection p t X Y a w

def PartitionAverageLimitStatement : Prop :=
  ∀ w : Path, IntervalIntegrable (fun s => w (clampTime s)) realTimeLaw 0 1 ∧
    ∀ (n : ℕ → ℕ) (p : (l : ℕ) → Fin (n l+1) → Time),
      (∀ l, validPartition (p l)) → Tendsto (fun l => partitionMesh (p l)) atTop (𝓝 0) →
      Tendsto (fun l => partitionAverage (p l) w) atTop (𝓝 (pathAverage w))

def PartitionBridgeCorrectionFactsStatement : Prop :=
  ∀ w : Path, w zeroTime = 0 →
    ∀ (n : ℕ → ℕ) (p : (l : ℕ) → Fin (n l+1) → Time),
      (∀ l, validPartition (p l)) → Tendsto (fun l => partitionMesh (p l)) atTop (𝓝 0) →
      ∀ (t : Duration) (X Y a : R3),
        Tendsto (fun l => partitionSum (p l) a (bridgePath t X Y w)-
          (2*t.val) • partitionSum (p l) 0 w) atTop (𝓝 (bridgeCorrection t X Y a w))

def ArbitraryBridgeCorrectionStatement : Prop :=
  PartitionBridgeCorrectionStatement → PartitionAverageLimitStatement →
    PartitionBridgeCorrectionFactsStatement

def TrapezoidAverageStatement : Prop :=
  ∀ w : Path, IntervalIntegrable (fun s => w (clampTime s)) realTimeLaw 0 1 ∧
    Tendsto (fun m => trapezoidAverage m w) atTop (𝓝 (pathAverage w))

def BridgeCorrectionLimitStatement : Prop :=
  BridgeFiniteCorrectionStatement → TrapezoidAverageStatement →
  ∀ w : Path, w zeroTime = 0 → ∀ (t : Duration) (X Y a : R3),
    Tendsto (fun m => singleLeftSum m a (bridgePath t X Y w) -
      (2*t.val) • singleLeftSum m 0 w) atTop (𝓝 (bridgeCorrection t X Y a w))

def BridgeConvergenceEquivalenceStatement : Prop :=
  BridgeFiniteCorrectionStatement → TrapezoidAverageStatement → BridgeCorrectionLimitStatement →
  ∀ w : Path, w zeroTime = 0 → ∀ (t : Duration) (X Y a : R3),
    (converges a (bridgePath t X Y w) ↔ converges 0 w) ∧
    (converges 0 w → singleArea a (bridgePath t X Y w) =
      (2*t.val) • singleArea 0 w + bridgeCorrection t X Y a w)

def CommonBridgeEventStatement : Prop :=
  ∀ (n : ℕ) (p : Fin (n+1) → Time), validPartition p →
    ∃ E : Set Path, MeasurableSet E ∧ wiener3 Eᶜ = 0 ∧
      ∀ w ∈ E, ∀ (t : Duration) (X Y a : R3),
        converges a (bridgePath t X Y w) ∧
        (∀ k : Fin n, converges a
          (segment (p k.castSucc) (p k.succ) (bridgePath t X Y w))) ∧
        singleArea a (bridgePath t X Y w) = pieceArea p a (bridgePath t X Y w)

def DriftCutTransferStatement : Prop :=
  BridgeFiniteCorrectionStatement → TrapezoidAverageStatement →
  AlgebraPackageStatement → PolygonConcatenationStatement →
  ∀ (n : ℕ) (p : Fin (n+1) → Time), validPartition p → ∀ w : Path,
    (∀ a : R3, converges a w ∧
      (∀ k : Fin n, converges a (segment (p k.castSucc) (p k.succ) w)) ∧
      singleArea a w = pieceArea p a w) →
    ∀ (c : ℝ) (v h a : R3), converges a (driftPath c v h w) ∧
      (∀ k : Fin n, converges a (segment (p k.castSucc) (p k.succ) (driftPath c v h w))) ∧
      singleArea a (driftPath c v h w) = pieceArea p a (driftPath c v h w)

def CommonEventConstructionStatement : Prop :=
  AreaBorelStatement → AlgebraPackageStatement → WienerConvergenceStatement →
  PartitionIndependenceStatement → SegmentWienerLawStatement →
  WienerCutConvergenceStatement → WienerAdditivityStatement → PolygonConcatenationStatement →
  BridgeFiniteCorrectionStatement → TrapezoidAverageStatement → BridgeCorrectionLimitStatement →
  BridgeConvergenceEquivalenceStatement → DriftCutTransferStatement →
  CommonBridgeEventStatement

def BridgeLawRepresentationStatement : Prop :=
  ∀ (t : Duration) (X Y : R3),
    MeasurePreserving (bridgePath t X Y) wiener3 (singleBridge t X Y)

def BridgePartitionFactsStatement : Prop :=
  ∀ (t : Duration) (X Y : R3) (n : ℕ) (p : Fin (n+1) → Time), validPartition p →
    ∀ᵐ x ∂singleBridge t X Y, ∀ a : R3,
      converges a x ∧ (∀ k : Fin n, converges a (segment (p k.castSucc) (p k.succ) x)) ∧
        singleArea a x = pieceArea p a x

def CommonEventPushforwardStatement : Prop :=
  AreaBorelStatement → CommonBridgeEventStatement → BridgeLawRepresentationStatement →
  BridgePartitionFactsStatement

/-- Arbitrary endpoint mixtures and all laws dominated by their mixture. -/
def MixtureAreaFactsStatement : Prop :=
  ∀ (η : Measure (Duration × (R3 × R3))),
    Measurable (fun z : Duration × (R3 × R3) => singleBridge z.1 z.2.1 z.2.2) →
    ∀ (σ : Measure Path),
      σ ≪ η.bind (fun z => singleBridge z.1 z.2.1 z.2.2) →
      ∀ (n : ℕ) (p : Fin (n+1) → Time), validPartition p →
        ∀ᵐ x ∂σ, ∀ a : R3, converges a x ∧
          (∀ k : Fin n, converges a (segment (p k.castSucc) (p k.succ) x)) ∧
          singleArea a x = pieceArea p a x

def MixtureTransferStatement : Prop :=
  AreaBorelStatement → BridgePartitionFactsStatement → MixtureAreaFactsStatement

end SFLean.Full.Area
