module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

noncomputable section
open scoped Topology ComplexOrder

namespace SFLean.Full.W.AMM21

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem symmetric_norm_sub_positive (F : H →L[ℂ] H) (hF : F.IsSymmetric) :
    (((‖F‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) - F).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro x y
    change inner ℂ (((‖F‖ : ℂ) • (1 : H →L[ℂ] H) - F) x) y =
      inner ℂ x (((‖F‖ : ℂ) • (1 : H →L[ℂ] H) - F) y)
    simp only [sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, hF.apply_clm]
  · intro x
    change 0 ≤ (inner ℂ ((((‖F‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) - F) x) x).re
    simp only [sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, inner_self_eq_norm_sq_to_K]
    have hb : (inner ℂ (F x) x).re ≤ ‖F‖ * ‖x‖ ^ 2 := by
      calc
        _ ≤ ‖inner ℂ (F x) x‖ := Complex.re_le_norm _
        _ ≤ ‖F x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖F‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (F.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring
    norm_cast
    exact sub_nonneg.mpr hb

/-- A bounded nonnegative form perturbation is absorbed by a Hilbert space equivalence. -/
theorem positive_form_change (T Q : H →L[ℂ] H) (hQ : Q.IsPositive) :
    ∃ e : H ≃L[ℂ] H, ∀ u v,
      inner ℂ (e u) (e v) = inner ℂ u v + inner ℂ (T u) (Q (T v)) := by
  let A : H →L[ℂ] H := 1 + T.adjoint.comp (Q.comp T)
  have hA : A.IsPositive :=
    ContinuousLinearMap.isPositive_one.add (hQ.adjoint_conj T)
  have hunit : IsUnit A := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (c := 1) zero_lt_one
    intro x
    have hdiag : (inner ℂ (A x) x).re =
        ‖x‖ ^ 2 + (inner ℂ (Q (T x)) (T x)).re := by
      simp only [A, add_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, Complex.add_re]
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have hnonneg := hQ.re_inner_nonneg_left (T x)
    change 0 ≤ (inner ℂ (Q (T x)) (T x)).re at hnonneg
    simp only [NNReal.coe_one, mul_one]
    exact (by rw [hdiag]; linarith : ‖x‖ ^ 2 ≤ (inner ℂ (A x) x).re).trans
      (Complex.re_le_norm _)
  have hnonneg : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr hA
  obtain ⟨a, ha⟩ := (CFC.isUnit_sqrt_iff A hnonneg).mpr hunit
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.unitsEquiv ℂ H a
  have he : e.toContinuousLinearMap = CFC.sqrt A := ha
  have hs : (CFC.sqrt A).IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSymmetric
  refine ⟨e, fun u v => ?_⟩
  change inner ℂ (e.toContinuousLinearMap u) (e.toContinuousLinearMap v) = _
  rw [he, hs.apply_clm]
  change inner ℂ u ((CFC.sqrt A * CFC.sqrt A) v) = _
  rw [CFC.sqrt_mul_sqrt_self A hnonneg]
  simp only [A, add_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]

end SFLean.Full.W.AMM21
