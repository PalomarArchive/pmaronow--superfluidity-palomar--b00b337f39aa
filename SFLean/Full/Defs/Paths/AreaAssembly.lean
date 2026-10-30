module

public import SFLean.Full.Defs.Paths.AreaNodes

@[expose] public section

/-! Container path normalization and the area obligations assembled explicitly. -/
noncomputable section
open MeasureTheory Set Filter
namespace SFLean.Full.Defs.Paths

def ContainerPathPackageStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) (x₀ : R3),
    1 ≤ N → 0 < a → IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
    (containerAllowed N L a Ω).Nonempty →
    containerPartition N L a Ω β ≠ 0 ∧ containerPartition N L a Ω β ≠ ⊤ ∧
    IsProbabilityMeasure (containerBose N L a Ω β) ∧
    Measurable (area N x₀) ∧ MemLp (area N x₀) 2 (containerBose N L a Ω β) ∧
    ∀ᵐ s ∂containerBose N L a Ω β, ∀ x₀' : R3, area N x₀ s = area N x₀' s

theorem assemble_container_area (hdom : DomainMeasurableStatement)
    (hsmall : BridgeSmallBallStatement) (hnorm : ContainerNormalizerStatement)
    (hborel : AreaBorelStatement) (hmid : AreaMidpointStatement)
    (hincrement : AreaIncrementIdentityStatement) (hbound : AreaIncrementBoundStatement)
    (hconv : AreaConvergenceStatement) (hend : AreaEndpointBoundStatement)
    (hbose : ContainerAreaStatement) : ContainerPathPackageStatement := by
  intro N L a Ω β x₀ hN ha hopen hbounded hnonempty hallowed
  obtain ⟨hz, hf⟩ := hnorm hdom hsmall N L a Ω β hN ha hopen hbounded hnonempty hallowed
  have hp : IsProbabilityMeasure (containerBose N L a Ω β) := by
    constructor
    change (containerPartition N L a Ω β)⁻¹ * containerPartition N L a Ω β = 1
    exact ENNReal.inv_mul_cancel hz hf
  exact ⟨hz, hf, hp,
    hbose hborel hmid hincrement hbound hconv hend N L a Ω β x₀ hN ha hopen hbounded hnonempty hallowed hz hf⟩

end SFLean.Full.Defs.Paths
