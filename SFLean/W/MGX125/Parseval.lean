module

public import SFLean.Full.Operators.Fix.Reuse.OPW046.HeatSeries

@[expose] public section

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.MGX125

theorem parseval_of_hasSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : ℕ → H} (hu : Orthonormal ℂ u) (a : ℕ → ℂ) (v : H)
    (ha : HasSum (fun k => a k • u k) v) :
    (∑' k, ‖inner ℂ (u k) v‖ ^ 2) = ‖v‖ ^ 2 := by
  classical
  have hc (k : ℕ) : inner ℂ (u k) v = a k := by
    have hleft := ha.mapL (innerSL ℂ (u k))
    have hright : HasSum (fun j => inner ℂ (u k) (a j • u j)) (a k) := by
      convert hasSum_ite_eq k (a k) using 1
      funext j
      rw [inner_smul_right, orthonormal_iff_ite.mp hu]
      by_cases hj : j = k
      · subst j
        simp
      · simp [hj, Ne.symm hj]
    exact hleft.unique hright
  have hn : HasSum (fun k => ‖a k‖ ^ 2) (‖v‖ ^ 2) := by
    change Tendsto (fun S : Finset ℕ => ∑ k ∈ S, ‖a k‖ ^ 2)
      (SummationFilter.unconditional ℕ).filter (𝓝 (‖v‖ ^ 2))
    simpa only [SFLean.Full.Operators.Fix.Reuse.OPW046.orthonormal_norm_sum_sq hu] using
      ha.norm.pow 2
  simpa only [hc] using hn.tsum_eq

end SFLean.Full.W.MGX125
