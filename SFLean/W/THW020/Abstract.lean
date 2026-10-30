module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

noncomputable section

namespace SFLean.Full.W.THW020

theorem compact_positive_form_inverse
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : E →L[ℂ] H) (hJ : IsCompactOperator J)
    (Q : H →L[ℂ] H) (hQ : Q.IsPositive) :
    ∃ R : H →L[ℂ] H, R.IsPositive ∧ IsCompactOperator R ∧
      ∀ f : H, ∃ u : E, J u = R f ∧
        ∀ v : E, inner ℂ v u + inner ℂ (J v) (Q (J u)) = inner ℂ (J v) f := by
  let A : E →L[ℂ] E := 1 + J.adjoint.comp (Q.comp J)
  have hA : A.IsPositive :=
    ContinuousLinearMap.isPositive_one.add (hQ.adjoint_conj J)
  have hunit : IsUnit A := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (c := 1) zero_lt_one
    intro x
    have hdiag : (inner ℂ (A x) x).re =
        ‖x‖ ^ 2 + (inner ℂ (Q (J x)) (J x)).re := by
      simp only [A, add_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, Complex.add_re]
      congr 1
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    have hnonneg := hQ.re_inner_nonneg_left (J x)
    change 0 ≤ (inner ℂ (Q (J x)) (J x)).re at hnonneg
    simpa only [NNReal.coe_one, mul_one] using
      (show ‖x‖ ^ 2 ≤ ‖inner ℂ (A x) x‖ from
        (by linarith : ‖x‖ ^ 2 ≤ (inner ℂ (A x) x).re).trans (Complex.re_le_norm _))
  obtain ⟨a, ha⟩ := hunit
  let e : E ≃L[ℂ] E := ContinuousLinearEquiv.unitsEquiv ℂ E a
  have he : e.toContinuousLinearMap = A := ha
  have hepos : e.toLinearEquiv.toLinearMap.IsPositive := by
    change e.toContinuousLinearMap.toLinearMap.IsPositive
    rw [he]
    exact hA
  have hinv : e.symm.toContinuousLinearMap.IsPositive :=
    hepos.toLinearMap_symm
  let R : H →L[ℂ] H := J.comp (e.symm.toContinuousLinearMap.comp J.adjoint)
  refine ⟨R, hinv.conj_adjoint J, hJ.comp_clm _, ?_⟩
  intro f
  refine ⟨e.symm (J.adjoint f), rfl, ?_⟩
  intro v
  have hsolve : A (e.symm (J.adjoint f)) = J.adjoint f := by
    rw [← he]
    exact e.apply_symm_apply _
  have hweak := congrArg (fun z => inner ℂ v z) hsolve
  simpa only [A, add_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right] using hweak

end SFLean.Full.W.THW020
