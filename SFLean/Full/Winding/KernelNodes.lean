module

public import SFLean.Full.Winding.Targets
public import SFLean.Full.Defs.Paths.BridgeNodes

@[expose] public section

/-! Path-only normalization and the two half-time overlap identities.
No Hamiltonian, spectral resolution, or operator trace is used here.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Winding
open SFLean.Full.Defs.Paths

def NormalizerFiniteStatement : Prop :=
  GaussianLatticeBoundStatement → EuclideanEndpointStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Std N L a → partition N L a β ≠ ⊤
def NormalizerPositiveStatement : Prop :=
  DomainMeasurableStatement → BridgeSmallBallStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Std N L a → partition N L a β ≠ 0
def WindingMeasurableStatement : Prop :=
  LiftDisplacementMeasurableStatement → ∀ (N : ℕ) (L : Length), Measurable (winding N L)
def PartitionDiagonalStatement : Prop :=
  EuclideanKernelMeasurableStatement → BridgeRepresentativeStatement → DomainMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration),
    partition N L a β = ∫⁻ X in allowed N L a, symmetrizedKernel N L a β X X
      ∂torusLebesgue N L
def SymmetrizedKernelSplitStatement : Prop :=
  EuclideanKernelMeasurableStatement → BridgeRepresentativeStatement → DomainMeasurableStatement →
  EuclideanBridgeSplitStatement → TorusKilledSplitStatement → TorusKilledSymmetryStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β γ : Duration) (X Z : Configuration N L),
    X ∈ allowed N L a → Z ∈ allowed N L a →
    (∫⁻ Y in allowed N L a, symmetrizedKernel N L a β X Y * symmetrizedKernel N L a γ Y Z
      ∂torusLebesgue N L) = symmetrizedKernel N L a (addDuration β γ) X Z
def KernelTranslationStatement : Prop :=
  BridgeRepresentativeStatement → ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (v : R3) (X Y : Configuration N L),
    symmetrizedKernel N L a β (translate N L v X) (translate N L v Y) =
      symmetrizedKernel N L a β X Y
def TranslationPreservingStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (v : R3),
    MeasurePreserving (translate N L v)
      ((torusLebesgue N L).restrict (allowed N L a))
      ((torusLebesgue N L).restrict (allowed N L a))
def KernelBorelStatement : Prop :=
  EuclideanKernelMeasurableStatement → BridgeRepresentativeStatement → DomainMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration),
    Measurable (fun p : Configuration N L × Configuration N L =>
      symmetrizedKernel N L a β p.1 p.2)
def halfKernel (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :=
  symmetrizedKernel N L a (halfDuration β)
def OverlapFactorization (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Prop :=
  (∀ v : R3, overlap N L a β v =
    ∫⁻ X in allowed N L a, ∫⁻ Y in allowed N L a,
      halfKernel N L a β X Y * halfKernel N L a β X (translate N L v Y)
      ∂torusLebesgue N L ∂torusLebesgue N L) ∧
  (∫⁻ X in allowed N L a, ∫⁻ Y in allowed N L a,
    halfKernel N L a β X Y ^ 2 ∂torusLebesgue N L ∂torusLebesgue N L) = partition N L a β
def OverlapFactorizationStatement : Prop :=
  EuclideanKernelMeasurableStatement → BridgeRepresentativeStatement → DomainMeasurableStatement →
  EuclideanBridgeSplitStatement → TorusKilledSplitStatement → TorusKilledSymmetryStatement →
  SymmetrizedKernelSplitStatement → KernelTranslationStatement → PartitionDiagonalStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Std N L a → OverlapFactorization N L a β
def OverlapCauchyStatement : Prop :=
  TranslationPreservingStatement → EuclideanKernelMeasurableStatement →
  BridgeRepresentativeStatement → DomainMeasurableStatement → KernelBorelStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration), Std N L a →
    partition N L a β ≠ ⊤ → OverlapFactorization N L a β →
    ∀ v : R3, overlap N L a β v ≤ partition N L a β
def OverlapLatticeStatement : Prop :=
  PartitionDiagonalStatement → EuclideanKernelMeasurableStatement →
  BridgeRepresentativeStatement → DomainMeasurableStatement →
  ∀ (N : ℕ) (L : Length) (a : ℝ) (β : Duration),
    overlap N L a β 0 = partition N L a β ∧
    ∀ v : R3, latticeShift L v → overlap N L a β v = partition N L a β

/-- Normalization is an elementary measure calculation once positive finite mass is proved. -/
theorem bose_probability (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (hzero : partition N L a β ≠ 0) (hfinite : partition N L a β ≠ ⊤) :
    IsProbabilityMeasure (bose N L a β) := by
  constructor
  change (partition N L a β)⁻¹ * partition N L a β = 1
  exact ENNReal.inv_mul_cancel hzero hfinite

/-- The overlap conclusion, assembled from the kernel leaves. -/
theorem assemble_overlap
    (hjoint : EuclideanKernelMeasurableStatement) (hrep : BridgeRepresentativeStatement)
    (hdom : DomainMeasurableStatement) (hsplit : EuclideanBridgeSplitStatement)
    (hkilled : TorusKilledSplitStatement) (hsymm : TorusKilledSymmetryStatement)
    (hboson : SymmetrizedKernelSplitStatement) (htrans : KernelTranslationStatement)
    (hdiag : PartitionDiagonalStatement) (hfactor : OverlapFactorizationStatement)
    (hhaar : TranslationPreservingStatement) (hborel : KernelBorelStatement)
    (hcs : OverlapCauchyStatement) (hlattice : OverlapLatticeStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (hstd : Std N L a)
    (hfinite : partition N L a β ≠ ⊤) : OverlapConclusion N L a β := by
  have hf := hfactor hjoint hrep hdom hsplit hkilled hsymm hboson htrans hdiag N L a β hstd
  have hb := hcs hhaar hjoint hrep hdom hborel N L a β hstd hfinite hf
  have hl := hlattice hdiag hjoint hrep hdom N L a β
  exact ⟨fun v => ⟨bot_le, hb v⟩, hl⟩

end SFLean.Full.Winding
