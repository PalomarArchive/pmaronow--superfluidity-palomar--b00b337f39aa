module

public import SFLean.Full.Operators.GibbsNodes
public import SFLean.Full.Operators.Easy

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.OPW030

open SFLean.Full.Operators

theorem integral_norm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ψ : Lp ℂ 2 μ) : (∫ x, ‖ψ x‖ ^ 2 ∂μ) = ‖ψ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner ψ ψ)]
  congr 1
  funext x
  exact norm_sq_eq_re_inner (𝕜 := ℂ) (ψ x)

theorem continuous_radiusSquared (N : ℕ) (n center : R3) :
    Continuous (radiusSquared (N := N) n center) := by
  unfold radiusSquared
  apply continuous_finsetSum
  intro j hj
  unfold cross3 position
  simp only [cross_apply]
  fun_prop

theorem cross3_norm_sq (n v : R3) :
    ‖cross3 n v‖ ^ 2 = ‖n‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ n v) ^ 2 := by
  simp_rw [norm_sq_eq_re_inner (𝕜 := ℝ),
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real,
    cross3, cross_dot_cross, dotProduct_comm (WithLp.ofLp v) (WithLp.ofLp n), sq]

theorem GibbsMultiplierIntegrabilityStatement_holds {X : Type*} [MeasurableSpace X] :
    SFLean.Full.Operators.GibbsMultiplierIntegrabilityStatement (X := X) := by
  intro μ observable C hmeas hbound ψ
  have hsq : Integrable (fun x => ‖ψ x‖ ^ 2) μ :=
    (Lp.memLp ψ).norm.integrable_sq
  have hpoint : ∀ x, ‖observable x * ‖ψ x‖ ^ 2‖ ≤ C * ‖ψ x‖ ^ 2 := by
    intro x
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound x) (sq_nonneg _)
  have hint : Integrable (fun x => observable x * ‖ψ x‖ ^ 2) μ :=
    (hsq.const_mul C).mono' (hmeas.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable ψ).norm.pow 2)) (Filter.Eventually.of_forall hpoint)
  refine ⟨hint, ?_⟩
  rw [multiplicationMoment, ite_eq_left hint]
  calc
    |∫ x, observable x * ‖ψ x‖ ^ 2 ∂μ| ≤
        ∫ x, ‖observable x * ‖ψ x‖ ^ 2‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun x => observable x * ‖ψ x‖ ^ 2) (μ := μ))
    _ ≤ ∫ x, C * ‖ψ x‖ ^ 2 ∂μ :=
      integral_mono hint.norm (hsq.const_mul C) hpoint
    _ = C * ‖ψ‖ ^ 2 := by rw [integral_const_mul, integral_norm_sq]

theorem RadiusObservableMeasurableStatement_holds :
    SFLean.Full.Operators.RadiusObservableMeasurableStatement := by
  intro N U a n center hopen
  exact (continuous_radiusSquared N n center).measurable.indicator
    (containerGeometry N U a hopen).1.measurableSet

theorem RadiusObservableBoundStatement_holds :
    SFLean.Full.Operators.RadiusObservableBoundStatement := by
  intro N U a n center R hR hn hU X
  classical
  by_cases hX : X ∈ containerAllowed N U a
  · simp only [radiusObservable, Set.indicator_of_mem hX]
    constructor
    · exact Finset.sum_nonneg (fun j hj => sq_nonneg _)
    · calc
        radiusSquared n center X ≤ ∑ j : Fin N, R ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hcross : ‖cross3 n (position X j - center)‖ ^ 2 ≤
              ‖position X j - center‖ ^ 2 := by
            rw [cross3_norm_sq, hn]
            nlinarith [sq_nonneg (inner ℝ n (position X j - center))]
          exact hcross.trans (pow_le_pow_left₀ (norm_nonneg _)
            (hU (position X j) (hX.1 j)) 2)
        _ = (N : ℝ) * R ^ 2 := by simp
  · simp only [radiusObservable, Set.indicator_of_notMem hX]
    exact ⟨le_rfl, mul_nonneg (Nat.cast_nonneg N) (sq_nonneg R)⟩

end SFLean.Full.W.OPW030
