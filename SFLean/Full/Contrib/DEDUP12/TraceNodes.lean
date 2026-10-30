module

public import SFLean.Full.Contrib.ACAL.Energy
public import SFLean.W.ARM.Permutation

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.DEDUP12
open SFLean.Full.Thermal.Energy

/-- The split-kernel trace with the full permutation projection. -/
def permutationTrace (p : Parameters) (h : HeatKernelData p.geometry)
    (j : ℕ) (W : Point → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.factorial j : ℝ)⁻¹) *
    ∑ π : Equiv.Perm (Fin j), ∫⁻ X : Config j,
      ENNReal.ofReal (splitKernel p.geometry h (radius p) j W p.T⁻¹ X
        (fun i => X (π i))) ∂configLaw p.geometry j

/-- The split-kernel trace with only the old labels symmetrized. -/
def oldLabelTrace (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) *
    ∑ π : Equiv.Perm (Fin n), ∫⁻ X : Config (n+1),
      ENNReal.ofReal (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X
        (fun i => X (SFLean.Full.W.ARM.fixZero n π i)))
        ∂configLaw p.geometry (n+1)

/-- Construct the labelled bounded-field kernel on both physical geometries.
The full labelled spectral resolution and positivity are separate from either
permutation trace identity. -/
def LabelledKernelStatement : Prop :=
  ACAL.WeakBasisStatement → SUPT.ScalarFKStatement →
    ∀ g : Geometry, geometryValid g → ∃ h : HeatKernelData g,
      SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h ∧
      KernelPositivityStatement g h

/-- Identify the symmetric minmax partition with the actual split-kernel trace.
The one-particle case is handled directly, so only two or more labels occur. -/
def SymmetricMinmaxTraceStatement : Prop :=
  SUPT.ProductTraceStatement → ∀ (p : Parameters), parametersValid p →
    ∀ h : HeatKernelData p.geometry,
      SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
      KernelPositivityStatement p.geometry h →
      ∀ n : ℕ, 1 ≤ n → ∀ W, boundedField W →
        partition p (n+1) W = permutationTrace p h (n+1) W

/-- Identify the old-label minmax partition on its own reducing carrier.
This is an equality of a spectral partition and a fixed kernel integral. -/
def DistinguishedMinmaxTraceStatement : Prop :=
  SUPT.ProductTraceStatement → ∀ (p : Parameters), parametersValid p →
    ∀ h : HeatKernelData p.geometry,
      SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h →
      KernelPositivityStatement p.geometry h →
      ∀ n : ℕ, 1 ≤ n → ∀ W, boundedField W →
        distinguishedPartition p (n+1) W = oldLabelTrace p h n W

end SFLean.Full.Contrib.DEDUP12
