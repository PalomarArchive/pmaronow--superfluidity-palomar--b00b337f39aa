module

public import SFLean.Full.Response.TraceNodes

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.WRX028

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem summable_of_local_majorants (f : ℕ → E → F)
    (hM : ∀ r : ℝ, 0 < r → ∃ M : ℕ → ℝ, Summable M ∧
      ∀ x ∈ Metric.closedBall (0 : E) r, ∀ k, ‖f k x‖ ≤ M k)
    (x : E) : Summable (fun k => f k x) := by
  obtain ⟨M, hMs, hMb⟩ := hM (‖x‖ + 1) (by positivity)
  exact .of_norm_bounded hMs (hMb x (by simp))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_tsum_of_local_majorants (f : ℕ → E → F)
    (hf : ∀ k, Continuous (f k))
    (hM : ∀ r : ℝ, 0 < r → ∃ M : ℕ → ℝ, Summable M ∧
      ∀ x ∈ Metric.closedBall (0 : E) r, ∀ k, ‖f k x‖ ≤ M k) :
    Continuous (fun x => ∑' k, f k x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨M, hMs, hMb⟩ := hM (‖x‖ + 1) (by positivity)
  apply (continuousOn_tsum (fun k => (hf k).continuousOn) hMs
    (fun k y hy => hMb y hy k)).continuousAt
  exact Metric.closedBall_mem_nhds_of_mem (by simp)

theorem hasFDerivAt_tsum_of_local_majorants (f : ℕ → E → F)
    (hf : ∀ k, Differentiable ℝ (f k))
    (hs : ∀ x, Summable (fun k => f k x))
    (hM : ∀ r : ℝ, 0 < r → ∃ M : ℕ → ℝ, Summable M ∧
      ∀ x ∈ Metric.closedBall (0 : E) r, ∀ k, ‖fderiv ℝ (f k) x‖ ≤ M k)
    (x : E) : HasFDerivAt (fun y => ∑' k, f k y)
      (∑' k, fderiv ℝ (f k) x) x := by
  obtain ⟨M, hMs, hMb⟩ := hM (‖x‖ + 1) (by positivity)
  have hx : x ∈ Metric.ball (0 : E) (‖x‖ + 1) := by simp
  exact hasFDerivAt_tsum_of_isPreconnected hMs Metric.isOpen_ball
    (convex_ball (0 : E) (‖x‖ + 1)).isPreconnected
    (fun k y _ => (hf k y).hasFDerivAt)
    (fun k y hy => hMb y (Metric.ball_subset_closedBall hy) k) hx (hs x) hx

/-- Summable bounds on each ball suffice for finite smoothness of a series. -/
theorem contDiff_tsum_of_local_majorants (n : ℕ) (f : ℕ → E → F)
    (hf : ∀ k, ContDiff ℝ n (f k))
    (hM : ∀ r : ℝ, 0 < r → ∃ M : ℕ → ℝ, Summable M ∧
      ∀ j : ℕ, j ≤ n → ∀ x ∈ Metric.closedBall (0 : E) r, ∀ k,
        ‖iteratedFDeriv ℝ j (f k) x‖ ≤ M k) :
    ContDiff ℝ n (fun x => ∑' k, f k x) := by
  induction n generalizing F with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    apply continuous_tsum_of_local_majorants f (fun k => (hf k).continuous)
    intro r hr
    obtain ⟨M, hMs, hMb⟩ := hM r hr
    exact ⟨M, hMs, fun x hx k => by simpa using hMb 0 le_rfl x hx k⟩
  | succ n ih =>
    have hvalues : ∀ r : ℝ, 0 < r → ∃ M : ℕ → ℝ, Summable M ∧
        ∀ x ∈ Metric.closedBall (0 : E) r, ∀ k, ‖f k x‖ ≤ M k := by
      intro r hr
      obtain ⟨M, hMs, hMb⟩ := hM r hr
      exact ⟨M, hMs, fun x hx k => by simpa using hMb 0 (Nat.zero_le _) x hx k⟩
    have hderivs : ∀ r : ℝ, 0 < r → ∃ M : ℕ → ℝ, Summable M ∧
        ∀ x ∈ Metric.closedBall (0 : E) r, ∀ k, ‖fderiv ℝ (f k) x‖ ≤ M k := by
      intro r hr
      obtain ⟨M, hMs, hMb⟩ := hM r hr
      exact ⟨M, hMs, fun x hx k => by
        simpa only [norm_iteratedFDeriv_one] using hMb 1 (by omega) x hx k⟩
    have hd := hasFDerivAt_tsum_of_local_majorants f
      (fun k => (hf k).differentiable (by simp))
      (summable_of_local_majorants f hvalues) hderivs
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun x => ∑' k, fderiv ℝ (f k) x, ?_, hd⟩
    apply ih (fun k => fderiv ℝ (f k))
    · intro k
      exact (hf k).fderiv_right (by simp)
    · intro r hr
      obtain ⟨M, hMs, hMb⟩ := hM r hr
      refine ⟨M, hMs, ?_⟩
      intro j hj x hx k
      rw [norm_iteratedFDeriv_fderiv]
      exact hMb (j + 1) (by omega) x hx k

theorem DominatedC2SeriesStatement_holds :
    SFLean.Full.Response.DominatedC2SeriesStatement := by
  intro g h
  refine ⟨?_, ?_, contDiff_tsum_of_local_majorants 2 g h.1 h.2⟩
  · intro j hj x
    apply summable_of_local_majorants (fun k y => iteratedFDeriv ℝ j (g k) y) ?_ x
    intro r hr
    obtain ⟨M, hMs, hMb⟩ := h.2 r hr
    exact ⟨M, hMs, fun y hy k => hMb j hj y hy k⟩
  · intro j hj r hr
    obtain ⟨M, hMs, hMb⟩ := h.2 r hr
    exact tendstoUniformlyOn_tsum_nat hMs (fun k x hx => hMb j hj x hx k)

end SFLean.Full.W.WRX028
