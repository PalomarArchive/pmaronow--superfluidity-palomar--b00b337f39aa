module

public import SFLean.Full.Area.InterfaceNodes

@[expose] public section

/-! Mathlib-only targets: all quantities reduce to PATH's concrete definitions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

def WienerCoreStatement : Prop :=
  WienerConvergenceStatement ∧ WienerExactMomentsStatement ∧
    ∀ g : R3 → ℝ, Measurable g → MemLp (fun w => g (w oneTime)) 2 wiener3 →
      Integrable (fun w => g (w oneTime) • singleArea 0 w) wiener3 ∧
        (∫ w, g (w oneTime) • singleArea 0 w ∂wiener3) = 0

def WienerSlabFactsStatement : Prop :=
  ∀ (n : ℕ) (p : Fin (n+1) → Time), validPartition p →
    ∀ᵐ w ∂wiener3, ∀ a : R3, singleArea a w = pieceArea p a w

def G0Statement : Prop :=
  AlgebraPackageStatement ∧ WienerCoreStatement ∧ PartitionIndependenceStatement ∧
  WienerSlabFactsStatement ∧ CommonBridgeEventStatement ∧ BridgePartitionFactsStatement ∧
  MixtureAreaFactsStatement ∧ BridgeExactMomentsStatement ∧ BridgeReferenceMomentStatement ∧
  PaperBridgeMomentsStatement ∧ PaperBridgeL1Statement ∧ FreeShortTimeStatement ∧
  FreeMagneticSplitStatement ∧ WienerRotationStatement ∧ BridgeRotationStatement ∧
  WienerCovarianceMatrixStatement ∧ BridgeCovarianceMatrixStatement ∧
  AreaBorelStatement ∧ AreaIncrementIdentityStatement ∧ PartitionBridgeCorrectionFactsStatement

def AreaPackageStatement : Prop :=
  G0Statement ∧ ContainerPathPackageStatement ∧ ContainerRotationStatement ∧ DownstreamAreaStatement

end SFLean.Full.Area
