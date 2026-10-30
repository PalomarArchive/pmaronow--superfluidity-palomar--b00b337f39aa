module

public import SFLean.Full.Contrib.ACAL.Profiles
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

noncomputable section
open Set
namespace SFLean.Full.W.ACAL
open SFLean.Full.Contrib.ACAL

theorem CentralBumpStatement_holds : CentralBumpStatement := by
  let chi : ContDiffBump (0 : ℝ) := ⟨1/3, 5/12, by norm_num, by norm_num⟩
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (chi : ℝ → ℝ) := chi.contDiff
  have hd : Continuous (deriv (chi : ℝ → ℝ)) := hs.continuous_deriv (by simp)
  have hc := chi.hasCompactSupport.deriv
  obtain ⟨M, hM⟩ := hd.norm.bddAbove_range_of_hasCompactSupport
    (hc.comp_left (by simp : ‖(0 : ℝ)‖ = 0))
  refine ⟨chi, max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    ⟨hs, fun x => ⟨chi.nonneg, chi.le_one⟩, ?_, ?_⟩, ?_⟩
  · intro x hx
    apply chi.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hx
  · intro x hx
    apply chi.zero_of_le_dist
    simpa only [Real.dist_eq, sub_zero] using hx
  · intro x
    exact (hM (mem_range_self x)).trans (le_max_left _ _)

end SFLean.Full.W.ACAL
