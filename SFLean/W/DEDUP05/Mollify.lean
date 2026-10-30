module

public import SFLean.W.NIX023.SmoothClearance
public import SFLean.W.DEDUP05.TorusMultiplier

@[expose] public section

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology BigOperators ContDiff Convolution

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

def flatToConfig (n : ℕ) : NIX023.Flat n →L[ℝ] Config n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun c =>
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Direction n => ℝ) (i,c)

theorem flatten_flatToConfig (n : ℕ) (x : NIX023.Flat n) :
    OAI.HardSphere.euclideanFlatten n (flatToConfig n x) = x := rfl

theorem flatToConfig_flatten (n : ℕ) (X : Config n) :
    flatToConfig n (OAI.HardSphere.euclideanFlatten n X) = X := rfl

def flatAverage {n : ℕ} (φ : ContDiffBump (0 : NIX023.Flat n))
    (f : NIX023.Flat n → ℂ) (x : NIX023.Flat n) : ℂ :=
  ∫ z, φ.normed (NIX023.flatLaw n) z • f (x-z) ∂NIX023.flatLaw n

theorem flatAverage_integrable {n : ℕ} (φ : ContDiffBump (0 : NIX023.Flat n))
    {f : NIX023.Flat n → ℂ} (hf : Continuous f) (x : NIX023.Flat n) :
    Integrable (fun z => φ.normed (NIX023.flatLaw n) z • f (x-z)) (NIX023.flatLaw n) :=
  (φ.continuous_normed.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.smul_right

theorem flatAverage_smooth {n : ℕ} (φ : ContDiffBump (0 : NIX023.Flat n))
    {f : NIX023.Flat n → ℂ} (hf : Continuous f) :
    ContDiff ℝ ∞ (flatAverage φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed hf.locallyIntegrable

theorem flatAverage_lipschitz {n : ℕ} (φ : ContDiffBump (0 : NIX023.Flat n))
    {f : NIX023.Flat n → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (flatAverage φ f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, flatAverage, flatAverage, ← integral_sub
    (flatAverage_integrable φ hf.continuous x) (flatAverage_integrable φ hf.continuous y)]
  calc
    _ ≤ ∫ z, φ.normed (NIX023.flatLaw n) z * ((K : ℝ)*dist x y) ∂NIX023.flatLaw n := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (Eventually.of_forall ?_)
      intro z
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed z)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed z)
      have h := hf.dist_le_mul (x-z) (y-z)
      rw [dist_sub_right] at h
      simpa only [dist_eq_norm] using h
    _ = (K : ℝ)*dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem flatAverage_bound {n : ℕ} (φ : ContDiffBump (0 : NIX023.Flat n))
    {f : NIX023.Flat n → ℂ} (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) (x : NIX023.Flat n) :
    ‖flatAverage φ f x‖ ≤ B := by
  calc
    _ ≤ ∫ z, φ.normed (NIX023.flatLaw n) z * B ∂NIX023.flatLaw n := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (Eventually.of_forall ?_)
      intro z
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed z)]
      exact mul_le_mul_of_nonneg_left (hf _) (φ.nonneg_normed z)
    _ = B := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem flatAverage_approximation {n : ℕ} (φ : ContDiffBump (0 : NIX023.Flat n))
    {f : NIX023.Flat n → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) (x : NIX023.Flat n) :
    dist (flatAverage φ f x) (f x) ≤ (K : ℝ)*φ.rOut := by
  apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  intro y hy
  exact (hf.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le K.coe_nonneg)

theorem flatAverage_vanish {n : ℕ} (φ : ContDiffBump (0 : NIX023.Flat n))
    {f : NIX023.Flat n → ℂ} {d : NIX023.Flat n → ℝ} {D : ℝ≥0} {a δ : ℝ}
    (hd : LipschitzWith D d) (hφ : (D : ℝ)*φ.rOut ≤ δ/2)
    (hf : ∀ x, d x < a+δ → f x = 0) (x : NIX023.Flat n) (hx : d x < a+δ/2) :
    flatAverage φ f x = 0 := by
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro z
  change φ.normed (NIX023.flatLaw n) z • f (x-z) = 0
  by_cases hz : φ.normed (NIX023.flatLaw n) z = 0
  · simp [hz]
  have hr : ‖z‖ < φ.rOut := by
    have hm : z ∈ Function.support (φ.normed (NIX023.flatLaw n)) := hz
    rw [φ.support_normed_eq] at hm
    exact mem_ball_zero_iff.mp hm
  have hdist : dist (x-z) x = ‖z‖ := by
    rw [dist_eq_norm]
    have he : x-z-x = -z := by abel
    rw [he, norm_neg]
  have h := hd.dist_le_mul (x-z) x
  rw [Real.dist_eq, hdist] at h
  have hb := le_abs_self (d (x-z)-d x)
  have hm := mul_le_mul_of_nonneg_left hr.le D.coe_nonneg
  rw [hf (x-z) (by linarith), smul_zero]

end SFLean.Full.W.DEDUP05
