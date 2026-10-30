module

public import SFLean.Full.Response.DerivativeNodes
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.WRX010

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_iteratedDeriv (g : E → ℂ) (A : ℝ →L[ℝ] E)
    (hc : ContDiff ℝ 2 g) (j : ℕ) (hj : j ≤ 2) (s : ℝ) :
    iteratedDeriv j (g ∘ A) s =
      iteratedFDeriv ℝ j g (A s) (fun _ => A 1) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,
    A.iteratedFDeriv_comp_right hc s (by exact_mod_cast hj)]
  rfl

theorem line_series_jets (g : ℕ → E → ℂ) (A : ℝ →L[ℝ] E)
    (hc : ∀ k, ContDiff ℝ 2 (g k))
    (hs : ∀ j : ℕ, j ≤ 2 → ∀ x, Summable
      (fun k => iteratedFDeriv ℝ j (g k) x))
    (hu : ∀ j : ℕ, j ≤ 2 → ∀ r : ℝ, 0 < r →
      TendstoUniformlyOn
        (fun n x => ∑ k ∈ Finset.range n, iteratedFDeriv ℝ j (g k) x)
        (fun x => ∑' k, iteratedFDeriv ℝ j (g k) x)
        atTop (Metric.closedBall (0 : E) r)) :
    HasDerivAt (fun s => ∑' k, g k (A s))
      (∑' k, deriv (g k ∘ A) 0) 0 ∧
    HasDerivAt (deriv (fun s => ∑' k, g k (A s)))
      (∑' k, deriv (deriv (g k ∘ A)) 0) 0 := by
  let f (k : ℕ) : ℝ → ℂ := g k ∘ A
  have hfc (k : ℕ) : ContDiff ℝ 2 (f k) := (hc k).comp A.contDiff
  let ev (j : ℕ) := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℂ
    (fun _ => A 1)
  have hs' (j : ℕ) (hj : j ≤ 2) (s : ℝ) :
      Summable (fun k => iteratedDeriv j (f k) s) := by
    simp_rw [f, line_iteratedDeriv _ _ (hc _) j hj]
    exact (ev j).summable (hs j hj (A s))
  have hu' (j : ℕ) (hj : j ≤ 2) (r : ℝ) (hr : 0 < r) :
      TendstoUniformlyOn
        (fun n s => ∑ k ∈ Finset.range n, iteratedDeriv j (f k) s)
        (fun s => ∑' k, iteratedDeriv j (f k) s)
        atTop (A ⁻¹' Metric.ball (0 : E) r) := by
    have h := (ev j).uniformContinuous.comp_tendstoUniformlyOn
      (((hu j hj r hr).mono Metric.ball_subset_closedBall).comp A)
    change TendstoUniformlyOn
      (fun n s => ev j (∑ k ∈ Finset.range n, iteratedFDeriv ℝ j (g k) (A s)))
      (fun s => ev j (∑' k, iteratedFDeriv ℝ j (g k) (A s))) atTop _ at h
    have heval (s : ℝ) := (ev j).map_tsum (hs j hj (A s))
    simpa only [map_sum, heval,
      f, line_iteratedDeriv _ _ (hc _) j hj, ev,
      ContinuousMultilinearMap.apply_apply] using h
  have hd (j : ℕ) (hj : j < 2) (s : ℝ) :
      HasDerivAt (fun t => ∑' k, iteratedDeriv j (f k) t)
        (∑' k, iteratedDeriv (j + 1) (f k) s) s := by
    let r := ‖A s‖ + 1
    apply hasDerivAt_of_tendstoUniformlyOn
      (f := fun n t => ∑ k ∈ Finset.range n, iteratedDeriv j (f k) t)
      (Metric.isOpen_ball.preimage A.continuous)
      (hu' (j + 1) (by omega) r (by dsimp [r]; positivity))
    · refine Filter.Eventually.of_forall fun n t _ => ?_
      have ht (k : ℕ) : HasDerivAt (iteratedDeriv j (f k))
          (iteratedDeriv (j + 1) (f k) t) t := by
        rw [iteratedDeriv_succ]
        exact ((hfc k).differentiable_iteratedDeriv j
          (by exact_mod_cast hj) t).hasDerivAt
      convert! (HasDerivAt.sum fun k (_ : k ∈ Finset.range n) => ht k) using 1
      funext u
      simp only [Finset.sum_apply]
    · intro t _
      exact (hs' j hj.le t).hasSum.tendsto_sum_nat
    · simp [Metric.mem_ball, dist_zero_right, r]
  have hfirst (s : ℝ) := hd 0 (by omega) s
  simp only [Nat.reduceAdd, iteratedDeriv_zero, iteratedDeriv_one] at hfirst
  constructor
  · exact hfirst 0
  · have heq : deriv (fun s => ∑' k, g k (A s)) =
        (fun s => ∑' k, deriv (f k) s) := by
      funext s
      exact (hfirst s).deriv
    rw [heq]
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, f] using hd 1 (by omega) 0

end SFLean.Full.W.WRX010
