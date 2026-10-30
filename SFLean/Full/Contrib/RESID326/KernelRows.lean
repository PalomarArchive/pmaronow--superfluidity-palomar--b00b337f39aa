module

public import SFLean.Full.Contrib.RESID221.HalfRows

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID326
open SFLean.Full.Thermal.Energy

/-- Square integrability of unaveraged rows in a nonzero labelled sector. -/
def LabelledRowSquareStatement : Prop :=
  ∀ (g : Geometry), geometryValid g → ∀ (h : HeatKernelData g),
    SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h →
    KernelPositivityStatement g h →
    ∀ (r : ℝ) (j : ℕ) (W : Point → ℝ) (s : ℝ),
      0 < r → 2 ≤ j → boundedField W → 0 < s →
      (∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) →
      ∀ᵐ X ∂configLaw g j,
        MemLp (fun Y => (h.labelled r j W s X Y : ℂ)) 2 (configLaw g j)

/-- Transposition and permutation covariance in a nonzero labelled sector,
expressed as the inverse-permutation law for a column. -/
def LabelledColumnBalanceStatement : Prop :=
  ∀ (g : Geometry), geometryValid g → ∀ (h : HeatKernelData g),
    SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h →
    KernelPositivityStatement g h →
    ∀ (r : ℝ) (j : ℕ) (W : Point → ℝ) (s : ℝ),
      0 < r → 2 ≤ j → boundedField W → 0 < s →
      (∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) →
      ∀ π : Equiv.Perm (Fin j), ∀ᵐ X ∂configLaw g j, ∀ᵐ Z ∂configLaw g j,
        h.labelled r j W s Z (fun i => X (π i)) =
          h.labelled r j W s X (fun i => Z (π⁻¹ i))

end SFLean.Full.Contrib.RESID326
