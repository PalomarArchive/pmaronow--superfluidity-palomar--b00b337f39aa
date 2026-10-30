module

public import SFLean.W.RESID329.Products
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace SFLean.Full.W.RESID329

def zeroBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def removedProfile (t : ℝ) : ℝ := zeroBump t * t

theorem removedProfile_smooth : ContDiff ℝ ∞ removedProfile :=
  zeroBump.contDiff.mul contDiff_id

theorem removedProfile_compact : HasCompactSupport removedProfile :=
  zeroBump.hasCompactSupport.mul_right

theorem removedProfile_lipschitz : ∃ K : NNReal, LipschitzWith K removedProfile :=
  ContDiff.lipschitzWith_of_hasCompactSupport removedProfile_compact removedProfile_smooth (by simp)

def shrink (ε t : ℝ) : ℝ := t - ε * removedProfile (t / ε)

theorem shrink_smooth (ε : ℝ) : ContDiff ℝ ∞ (shrink ε) :=
  contDiff_id.sub (contDiff_const.mul (removedProfile_smooth.comp (contDiff_id.div_const ε)))

theorem shrink_formula {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    shrink ε t = (1 - zeroBump (t / ε)) * t := by
  unfold shrink removedProfile
  field_simp

theorem shrink_bound {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : |shrink ε t| ≤ |t| := by
  rw [shrink_formula hε, abs_mul, abs_of_nonneg (sub_nonneg.mpr zeroBump.le_one)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [zeroBump.nonneg (x := t / ε)])

theorem shrink_zero {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : |t| ≤ ε) :
    shrink ε t = 0 := by
  rw [shrink_formula hε.ne']
  have hb : zeroBump (t / ε) = 1 := by
    apply zeroBump.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div,
      abs_of_pos hε, zeroBump] using (div_le_one hε).mpr ht
  rw [hb, sub_self, zero_mul]

theorem shrink_id {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 2 * ε < |t|) :
    shrink ε t = t := by
  rw [shrink_formula hε.ne']
  have hb : zeroBump (t / ε) = 0 := by
    apply zeroBump.zero_of_le_dist
    change 2 ≤ |t / ε - 0|
    rw [sub_zero, abs_div, abs_of_pos hε]
    exact (le_div_iff₀ hε).mpr ht.le
  rw [hb, sub_zero, one_mul]

theorem shrink_error {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |shrink ε t - t| ≤ 2 * ε := by
  by_cases ht : 2 * ε < |t|
  · rw [shrink_id hε ht, sub_self, abs_zero]
    positivity
  · rw [shrink_formula hε.ne']
    have he : (1 - zeroBump (t / ε)) * t - t = -zeroBump (t / ε) * t := by ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg zeroBump.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) zeroBump.le_one).trans (le_of_not_gt ht)

theorem shrink_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (shrink ε) (1 - deriv removedProfile (t / ε)) t := by
  have h := (hasDerivAt_id t).sub
    (((removedProfile_smooth.differentiable (by simp) (t / ε)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const ε)).const_mul ε)
  have he : ε * (deriv removedProfile (t / ε) * (1 / ε)) =
      deriv removedProfile (t / ε) := by field_simp
  rw [he] at h
  exact h

theorem shrink_lipschitz {K : NNReal} (hK : LipschitzWith K removedProfile)
    {ε : ℝ} (hε : 0 < ε) : LipschitzWith (1 + K) (shrink ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((shrink_smooth ε).differentiable (by simp))
  intro t
  change ‖deriv (shrink ε) t‖ ≤ ((1 + K : NNReal) : ℝ)
  rw [(shrink_hasDerivAt hε t).deriv]
  exact (norm_sub_le _ _).trans (by simpa using add_le_add_left (norm_deriv_le_of_lipschitz hK) 1)

theorem shrink_fderiv_id {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 2 * ε < |t|) :
    fderiv ℝ (shrink ε) t = ContinuousLinearMap.id ℝ ℝ := by
  have he : shrink ε =ᶠ[𝓝 t] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with y hy
    exact shrink_id hε hy
  rw [he.fderiv_eq]
  exact fderiv_id

end SFLean.Full.W.RESID329
