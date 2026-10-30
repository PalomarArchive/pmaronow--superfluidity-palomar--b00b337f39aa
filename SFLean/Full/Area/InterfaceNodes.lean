module

public import SFLean.Full.Area.RotationNodes

@[expose] public section

/-! Interfaces used by the slab, surgery, and magnetic-semigroup packages. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

def MixtureSquareBoundStatement : Prop :=
  AreaBorelStatement → AreaEndpointBoundStatement →
  ∀ (t : Duration) (R : ℝ), 0 < R → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (η : Measure (R3 × R3)), IsFiniteMeasure η →
      Measurable (fun z : R3 × R3 => singleBridge t z.1 z.2) →
      (∀ᵐ z ∂η, ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) →
      ∀ a : R3, ‖a‖ ≤ R →
        (∫⁻ x, ENNReal.ofReal (‖singleArea a x‖^2)
          ∂η.bind (fun z => singleBridge t z.1 z.2)) ≤ ENNReal.ofReal B * η univ

def DominatedMixtureL2Statement : Prop :=
  ∀ (t : Duration) (R : ℝ), 0 < R →
    ∀ (η : Measure (R3 × R3)), IsFiniteMeasure η →
      Measurable (fun z : R3 × R3 => singleBridge t z.1 z.2) →
      (∀ᵐ z ∂η, ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) →
      ∀ (C : NNReal) (σ : Measure Path),
        σ ≤ (C : ℝ≥0∞) • η.bind (fun z => singleBridge t z.1 z.2) →
        ∀ a : R3, ‖a‖ ≤ R → MemLp (singleArea a) 2 σ ∧
          Integrable (fun x => ‖singleArea a x‖^2) σ

def DominatedMixtureTransferStatement : Prop :=
  AreaBorelStatement → AreaEndpointBoundStatement → MixtureSquareBoundStatement →
  DominatedMixtureL2Statement

def ConditionalBridgeL1Statement : Prop :=
  ∀ (t : Duration) (X d : R3) (R : ℝ), 0 ≤ R → ‖d‖ ≤ R →
    ∀ (m : NNReal) (σ : Measure Path), 0 < m →
      σ univ = (m : ℝ≥0∞) → σ ≤ unnormalizedBridge t X (X+d) →
      Integrable (fun x => |singleArea X x 2|) ((m : ℝ≥0∞)⁻¹ • σ) ∧
      (∫ x, |singleArea X x 2| ∂(m : ℝ≥0∞)⁻¹ • σ) ≤
        (Real.rpow (4*Real.pi*t.val) (-3/2 : ℝ) *
          Real.sqrt (t.val^2/3+t.val*R^2/6)) / (m : ℝ)

def ConditionalL1TransferStatement : Prop :=
  PaperBridgeL1Statement → ConditionalBridgeL1Statement

def segmentDuration (t : Duration) (u v : Time) (h : u.val < v.val) : Duration :=
  ⟨t.val*(v.val-u.val), mul_pos t.property (sub_pos.mpr h)⟩

def BridgeSegmentDisintegrationStatement : Prop :=
  EuclideanBridgeSplitStatement →
  ∀ (t : Duration) (X Y : R3) (u v : Time) (h : u.val < v.val),
    (singleBridge t X Y).map (segment u v) =
      ((singleBridge t X Y).map (fun x => (x u, x v))).bind
        (fun z => singleBridge (segmentDuration t u v h) z.1 z.2)

def BridgeEndpointFourthStatement : Prop :=
  ∀ (t : Duration) (X Y : R3) (u : Time),
    MemLp (fun x => x u) 4 (singleBridge t X Y)

def BridgeSlabL2Statement : Prop :=
  ∀ (t : Duration) (X Y a : R3) (u v : Time), u.val < v.val →
    MemLp (fun x => singleArea a (segment u v x)) 2 (singleBridge t X Y) ∧
      Integrable (fun x => ‖singleArea a (segment u v x)‖^2) (singleBridge t X Y)

def BridgeSlabMomentTransferStatement : Prop :=
  AreaBorelStatement → BridgeReferenceMomentStatement → BridgeSegmentDisintegrationStatement →
  EuclideanBridgeSplitStatement → BridgeEndpointFourthStatement → BridgeSlabL2Statement

def PolygonShoelaceStatement : Prop :=
  ∀ (n : ℕ) (v : Fin (n+1) → R3),
    polygonSum v 0 2 = (1/2 : ℝ) * ∑ k : Fin n,
      (v k.castSucc 0*v k.succ 1-v k.castSucc 1*v k.succ 0)

def LatticePolygonScalingStatement : Prop :=
  ∀ (n : ℕ) (v : Fin (n+1) → (Fin 3 → ℤ)) (a : R3) (c : ℝ),
    polygonSum (fun k => c • integerVector (v k)+a) a =
      c^2 • polygonSum (fun k => integerVector (v k)) 0

def LatticeScalingTransferStatement : Prop :=
  PolygonSimilarityStatement → LatticePolygonScalingStatement

def DownstreamAreaStatement : Prop :=
  DominatedMixtureL2Statement ∧ ConditionalBridgeL1Statement ∧ BridgeSlabL2Statement ∧
    PolygonShoelaceStatement ∧ LatticePolygonScalingStatement

end SFLean.Full.Area
