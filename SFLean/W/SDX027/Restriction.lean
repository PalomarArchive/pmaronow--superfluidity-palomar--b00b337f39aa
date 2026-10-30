module

public import SFLean.Full.Thermal.Sandwich.Kernels
public import SFLean.W.SDX027.NormProducts
public import SFLean.W.SDX027.RectangularTrace

@[expose] public section

noncomputable section
open scoped BigOperators
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX027

variable {H F I J : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Restriction to a reducing isometric range preserves the projected product trace. -/
theorem SymmetricTraceRestrictionStatement_holds
    (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ F) :
    SFLean.Full.Thermal.Sandwich.SymmetricTraceRestrictionStatement a b := by
  intro i A T B S p q hpq hA hT hAp hTq hAB hTS hAP _hTP
  let v := i.toContinuousLinearMap
  let P := v.comp v.adjoint
  obtain ⟨K, c, hc⟩ := exists_summable_norm_products b hpq hA hT hAp hTq
  have hn (x : F) : ‖v.adjoint x‖ ≤ ‖x‖ := norm_adjoint_isometry_le i x
  have hP (x : F) : ‖P x‖ ≤ ‖x‖ := by
    change ‖i (v.adjoint x)‖ ≤ ‖x‖
    rw [i.norm_map]
    exact hn x
  have hl : Summable (fun k => ‖(P.comp A) (c k)‖ * ‖T (c k)‖) :=
    hc.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right (hP (A (c k))) (norm_nonneg _))
  have hr : Summable (fun k =>
      ‖(v.adjoint.comp A) (c k)‖ * ‖(v.adjoint.comp T) (c k)‖) :=
    hc.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k => mul_le_mul (hn (A (c k))) (hn (T (c k)))
        (norm_nonneg _) (norm_nonneg _))
  have hleft := trace_rectangular_product b c (P.comp A) T hl
  have hright := trace_rectangular_product a c (v.adjoint.comp A) (v.adjoint.comp T) hr
  have hTa : T.adjoint = T := hT.isSymmetric.clm_adjoint_eq
  have hleftOp : (P.comp A).comp T.adjoint = A * (v.comp v.adjoint) * T := by
    rw [hTa]
    change (P.comp A).comp T = (A.comp P).comp T
    have hcomm : P.comp A = A.comp P := hAP.symm
    rw [hcomm]
  have hrightOp : (v.adjoint.comp A).comp (v.adjoint.comp T).adjoint = B * S := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hTa]
    ext x
    have ht : T (v x) = v (S x) :=
      congrArg (fun R : H →L[ℂ] F => R x) hTS.symm
    have ha : A (v (S x)) = v (B (S x)) :=
      congrArg (fun R : H →L[ℂ] F => R (S x)) hAB.symm
    change v.adjoint (A (T (v x))) = B (S x)
    rw [ht, ha]
    exact congrArg (fun R : H →L[ℂ] H => R (B (S x))) i.adjoint_comp_self
  rw [hleftOp] at hleft
  rw [hrightOp] at hright
  refine ⟨hright.1, hleft.1, hleft.2.trans ?_⟩
  rw [hright.2]
  apply tsum_congr
  intro k
  change (inner ℂ (T (c k)) (v (v.adjoint (A (c k))))).re =
    (inner ℂ (v.adjoint (T (c k))) (v.adjoint (A (c k)))).re
  exact congrArg Complex.re
    (v.adjoint_inner_left (v.adjoint (A (c k))) (T (c k))).symm

end SFLean.Full.W.SDX027
