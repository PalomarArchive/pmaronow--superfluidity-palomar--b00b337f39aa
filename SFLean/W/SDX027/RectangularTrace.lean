module

public import SFLean.Full.Thermal.Sandwich.Trace
public import SFLean.W.ENW009.TraceExpansion

@[expose] public section

noncomputable section
open scoped BigOperators
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX027

variable {H F I J : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace H] [CompleteSpace F] in
/-- Absolute convergence of the two-basis expansion for a rectangular product. -/
theorem summable_rectangular_pair (a : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ F)
    (U V : F →L[ℂ] H) (h : Summable (fun j => ‖U (c j)‖ * ‖V (c j)‖)) :
    Summable (fun ji : J × I =>
      inner ℂ (V (c ji.1)) (a ji.2) * inner ℂ (a ji.2) (U (c ji.1))) := by
  apply summable_norm_iff.mp
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun j => (a.summable_inner_mul_inner (V (c j)) (U (c j))).norm, ?_⟩
  apply h.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
  intro j
  simpa only [mul_comm] using
    SFLean.Full.W.ENW009.inner_product_norm_sum_le a (V (c j)) (U (c j))

/-- A summable expansion computes the trace in every basis of the target space. -/
theorem trace_rectangular_product (a : HilbertBasis I ℂ H) (c : HilbertBasis J ℂ F)
    (U V : F →L[ℂ] H) (h : Summable (fun j => ‖U (c j)‖ * ‖V (c j)‖)) :
    Summable (diagonal a (U.comp V.adjoint)) ∧
      trace a (U.comp V.adjoint) = ∑' j, (inner ℂ (V (c j)) (U (c j))).re := by
  let K (ji : J × I) :=
    inner ℂ (V (c ji.1)) (a ji.2) * inner ℂ (a ji.2) (U (c ji.1))
  have hK : Summable K := summable_rectangular_pair a c U V h
  have hR : Summable (fun ji => (K ji).re) :=
    (hK.hasSum.mapL Complex.reCLM).summable
  have hr (j : J) : (∑' i, (K (j,i)).re) = (inner ℂ (V (c j)) (U (c j))).re :=
    ((a.hasSum_inner_mul_inner (V (c j)) (U (c j))).mapL Complex.reCLM).tsum_eq
  have hc (i : I) : (∑' j, (K (j,i)).re) = diagonal a (U.comp V.adjoint) i := by
    have hk (j : J) : K (j,i) =
        inner ℂ (U.adjoint (a i)) (c j) * inner ℂ (c j) (V.adjoint (a i)) := by
      dsimp [K]
      rw [← V.adjoint_inner_right, ← U.adjoint_inner_left, mul_comm]
    simp_rw [hk]
    rw [diagonal, ContinuousLinearMap.comp_apply, ← U.adjoint_inner_left]
    exact ((c.hasSum_inner_mul_inner (U.adjoint (a i)) (V.adjoint (a i))).mapL
      Complex.reCLM).tsum_eq
  refine ⟨?_, ?_⟩
  · simpa only [Prod.swap_prod_mk, hc] using hR.prod_symm.prod
  · have he := Summable.tsum_comm (f := fun j i => (K (j,i)).re) hR
    simpa only [trace, hc, hr] using he

/-- The adjoint of an isometry is a contraction, including on zero-dimensional spaces. -/
theorem norm_adjoint_isometry_le (i : H →ₗᵢ[ℂ] F) (x : F) :
    ‖i.toContinuousLinearMap.adjoint x‖ ≤ ‖x‖ := by
  calc
    _ ≤ ‖i.toContinuousLinearMap.adjoint‖ * ‖x‖ :=
      i.toContinuousLinearMap.adjoint.le_opNorm x
    _ ≤ 1 * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
      simpa only [ContinuousLinearMap.adjoint.norm_map] using i.norm_toContinuousLinearMap_le
    _ = _ := one_mul _

end SFLean.Full.W.SDX027
