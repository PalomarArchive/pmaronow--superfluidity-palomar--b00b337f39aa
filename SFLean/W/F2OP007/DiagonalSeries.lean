module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.F2OP007

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem orthonormal_sum_norm_sq (v : ℕ → H) (hv : Orthonormal ℂ v)
    (c : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, hv.inner_sum]
  simp only [map_sum, Complex.conj_mul']
  change (∑ i ∈ s, ((‖c i‖ : ℂ) ^ 2).re) = _
  simp [pow_two]

theorem diagonal_sum_norm_le (v : ℕ → H) (hv : Orthonormal ℂ v)
    (c : ℕ → ℂ) (s : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ C) :
    ‖∑ i ∈ s, c i • InnerProductSpace.rankOne ℂ (v i) (v i)‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have hn : ‖(∑ i ∈ s, c i • InnerProductSpace.rankOne ℂ (v i) (v i)) x‖ ^ 2 =
      ∑ i ∈ s, ‖c i‖ ^ 2 * ‖inner ℂ (v i) x‖ ^ 2 := by
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      InnerProductSpace.rankOne_apply, smul_smul]
    rw [orthonormal_sum_norm_sq v hv]
    simp only [norm_mul, mul_pow]
  have hs : (∑ i ∈ s, ‖c i‖ ^ 2 * ‖inner ℂ (v i) x‖ ^ 2) ≤ C ^ 2 * ‖x‖ ^ 2 := by
    calc
      _ ≤ ∑ i ∈ s, C ^ 2 * ‖inner ℂ (v i) x‖ ^ 2 :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2) (sq_nonneg _)
      _ = C ^ 2 * ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ C ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hv.sum_inner_products_le x) (sq_nonneg _)
  have hp : 0 ≤ C * ‖x‖ := mul_nonneg hC (norm_nonneg _)
  nlinarith [norm_nonneg ((∑ i ∈ s, c i • InnerProductSpace.rankOne ℂ (v i) (v i)) x)]

theorem diagonal_series_summable [CompleteSpace H] (v : ℕ → H)
    (hv : Orthonormal ℂ v) (c : ℕ → ℂ) (hc : Tendsto c atTop (𝓝 0)) :
    Summable (fun i => c i • InnerProductSpace.rankOne ℂ (v i) (v i)) := by
  classical
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hc (ε / 2) (half_pos hε)
  refine ⟨Finset.range n, fun s hs => ?_⟩
  apply (diagonal_sum_norm_le v hv c s (ε / 2) (half_pos hε).le ?_).trans_lt
    (by linarith)
  intro i hi
  have hni : n ≤ i := Nat.le_of_not_lt fun h =>
    (Finset.disjoint_left.mp hs hi (Finset.mem_range.mpr h))
  simpa only [dist_zero_right] using (hn i hni).le

end SFLean.Full.W.F2OP007
