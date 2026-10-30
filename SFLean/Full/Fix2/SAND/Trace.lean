module

public import SFLean.Full.Thermal.Sandwich.Comparison
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! A real product-kernel integral computes an actual reducing symmetric product trace. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich

variable {Y H F I J L : Type} [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Labelled heat, tested operator and reducing symmetric inclusion, with their actual kernels. -/
def TraceRealization (D : SlabData H F I J) (μ : Measure Y)
    (outer colored : Y → Y → ℝ) (b : HilbertBasis L ℂ (Lp ℂ 2 μ))
    (i : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (A T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (p q : ℝ) : Prop :=
  ConjugateExponents p q ∧ A.IsPositive ∧ T.IsPositive ∧
    FinitePowerTrace b A p ∧ FinitePowerTrace b T q ∧
    i.toContinuousLinearMap.comp (outerOperator D) = A.comp i.toContinuousLinearMap ∧
    i.toContinuousLinearMap.comp (testedOperator D) = T.comp i.toContinuousLinearMap ∧
    A.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).comp A ∧
    T.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).comp T ∧
    RealKernelRepresents μ (A * (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint)) outer ∧
    RealKernelRepresents μ T colored

/-- There is no scalar trace parameter: the output is the symmetric product in D. -/
def KernelTraceIdentityStatementV2 (D : SlabData H F I J) (μ : Measure Y)
    (outer colored : Y → Y → ℝ) (b : HilbertBasis L ℂ (Lp ℂ 2 μ))
    (i : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (A T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (p q : ℝ) : Prop :=
  Countable L → SFinite μ → TraceRealization D μ outer colored b i A T p q →
    KernelProductTraceStatement.{0,0} μ → SymmetricTraceRestrictionStatement D.original.basis b →
      KernelTraceIdentityStatement μ outer colored
        (trace D.original.basis (outerOperator D * testedOperator D))

theorem kernelTraceIdentityV2 (D : SlabData H F I J) (μ : Measure Y)
    (outer colored : Y → Y → ℝ) (b : HilbertBasis L ℂ (Lp ℂ 2 μ))
    (i : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (A T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (p q : ℝ) :
    KernelTraceIdentityStatementV2 D μ outer colored b i A T p q := by
  intro hcount hsfinite hreal hproduct hrestrict
  let : Countable L := hcount
  rcases hreal with ⟨hpq, hA, hT, hAp, hTq, hB, hS, hPA, hPT, houter, hcolored⟩
  obtain ⟨hint, _, heq⟩ := hproduct hsfinite L b
    (A * (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint)) T
    (fun x y => (outer x y : ℂ)) (fun x y => (colored x y : ℂ))
    houter.1 hcolored.1 houter.2 hcolored.2
  have hintR : Integrable (fun xy : Y × Y => outer xy.2 xy.1 * colored xy.1 xy.2)
      (μ.prod μ) := by
    have h := hint.re
    change Integrable (fun xy : Y × Y =>
      ((outer xy.2 xy.1 : ℂ) * (colored xy.1 xy.2 : ℂ)).re) (μ.prod μ) at h
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h
  have heqR : trace b (A * (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) * T) =
      ∫ xy : Y × Y, outer xy.2 xy.1 * colored xy.1 xy.2 ∂μ.prod μ := by
    rw [heq]
    have h := integral_re hint
    change (∫ xy : Y × Y, ((outer xy.2 xy.1 : ℂ) * (colored xy.1 xy.2 : ℂ)).re ∂μ.prod μ) =
      (∫ xy : Y × Y, (outer xy.2 xy.1 : ℂ) * (colored xy.1 xy.2 : ℂ) ∂μ.prod μ).re at h
    rw [← h]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hsym := hrestrict i A T (outerOperator D) (testedOperator D) p q
    hpq hA hT hAp hTq hB hS hPA hPT
  exact ⟨hintR, hsym.2.2.symm.trans heqR⟩

end SFLean.Full.Fix2.SAND
