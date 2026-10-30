module

public import SFLean.Full.Contrib.CCAL.Kernels
public import SFLean.W.THW018.Symmetry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CCAL68
open SFLean.Full.Thermal.Energy
open SFLean.Full.Fix2.THM1
open SFLean.Full.W.THW018

/-- Rows represent the actual labelled kernel at half the inverse temperature. -/
def HalfRowRepresentative (p : Parameters) (h : HeatKernelData p.geometry)
    (j : ℕ) (W : Point → ℝ) (f : Config j → Scalar p.geometry j) : Prop :=
  ∀ᵐ X ∂configLaw p.geometry j, ∀ᵐ Y ∂configLaw p.geometry j,
    f X Y = (h.labelled (radius p) j W (p.T⁻¹ / 2) X Y : ℂ)

/-- The restriction of the labelled form to its symmetric reducing carrier. -/
def SymmetricSpectralRestrictionStatement : Prop :=
  ∀ (p : Parameters) (h : HeatKernelData p.geometry), parametersValid p →
    LabelledHeatResolutionStatementV2 p.geometry h →
    ∀ j, 0 < j → nonzeroSector p.geometry (radius p) j →
    ∀ W, boundedField W → ∃ E : ℕ → ℝ, ∃ v : ℕ → Jet p.geometry j,
      Monotone E ∧ Orthonormal ℂ (fun k => (v k).1) ∧
      closure (Submodule.span ℂ (range (fun k => (v k).1)) :
        Set (Scalar p.geometry j)) = scalarCarrier p.geometry (radius p) j true ∧
      ∀ k, weakEigenvector p.geometry (radius p) j W (E k) (v k)

/-- Square-integrable labelled rows and their individual permutation Gram products.
The positivity here is for individual permutation contributions. -/
def LabelledHalfRowsStatement : Prop :=
  ∀ (p : Parameters) (h : HeatKernelData p.geometry), parametersValid p →
    LabelledHeatResolutionStatementV2 p.geometry h →
    ∀ j, 0 < j → ∀ W, boundedField W →
      ∃ f : Config j → Scalar p.geometry j, StronglyMeasurable f ∧
        HalfRowRepresentative p h j W f ∧
        ∀ π : Equiv.Perm (Fin j), ∀ᵐ X ∂configLaw p.geometry j,
          Integrable (fun Z =>
            h.labelled (radius p) j W (p.T⁻¹ / 2) X Z *
            h.labelled (radius p) j W (p.T⁻¹ / 2) Z (fun i => X (π i)))
              (configLaw p.geometry j) ∧
          splitKernel p.geometry h (radius p) j W p.T⁻¹ X (fun i => X (π i)) =
            (inner ℂ (f X) (reindexScalar p.geometry j π (f X))).re ∧
          0 ≤ (inner ℂ (f X) (reindexScalar p.geometry j π (f X))).re

/-- The projected labelled half-time operator has the native symmetric carrier
and acts on each weak form eigenvector by its scalar heat coefficient. -/
def ProjectedHalfRowActionStatement : Prop :=
  ∀ (p : Parameters) (h : HeatKernelData p.geometry), parametersValid p →
    LabelledHeatResolutionStatementV2 p.geometry h →
    ∀ j, 0 < j → ∀ W, boundedField W →
    ∀ f : Config j → Scalar p.geometry j, HalfRowRepresentative p h j W f →
      (∀ᵐ X ∂configLaw p.geometry j,
        symmetrizeScalar p.geometry j (f X) ∈ scalarCarrier p.geometry (radius p) j true) ∧
      ∀ (E : ℝ) (v : Jet p.geometry j),
        weakEigenvector p.geometry (radius p) j W E v →
        ∀ᵐ X ∂configLaw p.geometry j,
          inner ℂ (symmetrizeScalar p.geometry j (f X)) v.1 =
            (Real.exp (-(p.T⁻¹ / 2) * E) : ℂ) * v.1 X

end SFLean.Full.Contrib.CCAL68
