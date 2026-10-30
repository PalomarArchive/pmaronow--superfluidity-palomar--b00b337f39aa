module

public import SFLean.W.NIX023.Weak
public import OAI.Analysis.HardSphere.Geometry.MollifiedCloseCountMultiplier

@[expose] public section

noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology BigOperators ContDiff Convolution

namespace SFLean.Full.W.NIX023

open SFLean.Full.Operators SFLean.Full.Normal

abbrev Flat (N : ℕ) := EuclideanSpace ℝ (Direction N)

abbrev flatLaw (N : ℕ) : Measure (Flat N) := MeasureSpace.volume

theorem flatProject_lipschitz (N : ℕ) (L : Length) :
    LipschitzWith 1 (OAI.HardSphere.euclideanProject (ι := Fin N) L) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro c
  change dist ((x (i, c) : ℝ) : AddCircle L.val) (y (i, c) : AddCircle L.val) ≤ dist x y
  rw [dist_eq_norm, ← AddCircle.coe_sub, dist_eq_norm]
  exact QuotientAddGroup.norm_mk_le_norm.trans (PiLp.norm_apply_le (x - y) (i, c))

def mollify {N : ℕ} (L : Length) (φ : ContDiffBump (0 : Flat N))
    (f : Configuration N L → ℂ) (Z : Configuration N L) : ℂ :=
  ∫ y, φ.normed (flatLaw N) y • f (Z - OAI.HardSphere.euclideanProject L y) ∂flatLaw N

theorem mollify_integrable {N : ℕ} (L : Length) (φ : ContDiffBump (0 : Flat N))
    (f : Configuration N L → ℂ) (hf : Continuous f) (Z : Configuration N L) :
    Integrable (fun y => φ.normed (flatLaw N) y •
      f (Z - OAI.HardSphere.euclideanProject L y)) (flatLaw N) :=
  (φ.continuous_normed.smul
    (hf.comp (continuous_const.sub (OAI.HardSphere.euclideanProject_continuous L)))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.smul_right

theorem mollify_flatLift {N : ℕ} (L : Length) (φ : ContDiffBump (0 : Flat N))
    (f : Configuration N L → ℂ) :
    (fun x : Flat N => mollify L φ f (OAI.HardSphere.euclideanProject L x)) =
      φ.normed (flatLaw N) ⋆[lsmul ℝ ℝ, flatLaw N]
        (fun x => f (OAI.HardSphere.euclideanProject L x)) := by
  funext x
  simp only [mollify, convolution, lsmul_apply, OAI.HardSphere.euclideanProject_sub]

theorem mollify_smooth {N : ℕ} (L : Length) (φ : ContDiffBump (0 : Flat N))
    (f : Configuration N L → ℂ) (hf : Continuous f) :
    ContDiff ℝ ∞ (fun Y : Lift N => mollify L φ f (project N L Y)) := by
  have hflat : ContDiff ℝ ∞
      (fun x : Flat N => mollify L φ f (OAI.HardSphere.euclideanProject L x)) := by
    rw [mollify_flatLift]
    exact φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
      (hf.comp (OAI.HardSphere.euclideanProject_continuous L)).locallyIntegrable
  exact hflat.comp (OAI.HardSphere.euclideanFlatten N).contDiff

theorem mollify_lipschitz {N : ℕ} (L : Length) (φ : ContDiffBump (0 : Flat N))
    {f : Configuration N L → ℂ} (hf : Continuous f) {K : ℝ≥0}
    (hK : LipschitzWith K (fun x : Flat N => f (OAI.HardSphere.euclideanProject L x))) :
    LipschitzWith K (fun x : Flat N => mollify L φ f (OAI.HardSphere.euclideanProject L x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, mollify, mollify, ← integral_sub
    (mollify_integrable L φ f hf _) (mollify_integrable L φ f hf _)]
  calc
    _ ≤ ∫ z, φ.normed (flatLaw N) z * ((K : ℝ) * dist x y) ∂flatLaw N := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (Eventually.of_forall ?_)
      intro z
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed z)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed z)
      have hh := hK.dist_le_mul (x - z) (y - z)
      rw [dist_sub_right] at hh
      simpa only [OAI.HardSphere.euclideanProject_sub, dist_eq_norm] using hh
    _ = (K : ℝ) * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem mollify_approximation {N : ℕ} (L : Length) (φ : ContDiffBump (0 : Flat N))
    {f : Configuration N L → ℂ} (hf : Continuous f) {K : ℝ≥0}
    (hK : LipschitzWith K (fun x : Flat N => f (OAI.HardSphere.euclideanProject L x)))
    (Z : Configuration N L) :
    dist (mollify L φ f Z) (f Z) ≤ (K : ℝ) * φ.rOut := by
  obtain ⟨x, rfl⟩ := OAI.HardSphere.euclideanProject_surjective L Z
  rw [show mollify L φ f (OAI.HardSphere.euclideanProject L x) =
    (φ.normed (flatLaw N) ⋆[lsmul ℝ ℝ, flatLaw N]
      (fun y => f (OAI.HardSphere.euclideanProject L y))) x from
    congrFun (mollify_flatLift L φ f) x]
  apply φ.dist_normed_convolution_le
    (hf.comp (OAI.HardSphere.euclideanProject_continuous L)).aestronglyMeasurable
  intro y hy
  exact (hK.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le K.coe_nonneg)

theorem mollify_clearance {n : ℕ} {L : Length} {a δ : ℝ}
    (φ : ContDiffBump (0 : Flat (n + 1))) (hφ : φ.rOut ≤ δ / 4)
    {f : Configuration (n + 1) L → ℂ}
    (hf : ∀ Z, (∃ i : Fin n, torusDistance L (Z 0) (Z i.succ) < a + δ) → f Z = 0) :
    ∀ Z, (∃ i : Fin n, torusDistance L (Z 0) (Z i.succ) < a + δ / 2) →
      mollify L φ f Z = 0 := by
  rintro Z ⟨i, hi⟩
  apply integral_eq_zero_of_ae
  filter_upwards [] with y
  by_cases hy : φ.normed (flatLaw (n + 1)) y = 0
  · simp [hy]
  have hr : ‖y‖ < φ.rOut := by
    have hm : y ∈ Function.support (φ.normed (flatLaw (n + 1))) := hy
    rw [φ.support_normed_eq] at hm
    exact mem_ball_zero_iff.mp hm
  have h0 := OAI.HardSphere.euclideanProject_move_one_le L Z y 0
  have h1 := OAI.HardSphere.euclideanProject_move_one_le L Z y i.succ
  have ht := OAI.HardSphere.torusDistance_triangle' L
    ((Z - OAI.HardSphere.euclideanProject L y) 0) (Z 0)
    ((Z - OAI.HardSphere.euclideanProject L y) i.succ)
  have hu := OAI.HardSphere.torusDistance_triangle' L (Z 0) (Z i.succ)
    ((Z - OAI.HardSphere.euclideanProject L y) i.succ)
  have hc : torusDistance L ((Z - OAI.HardSphere.euclideanProject L y) 0)
      ((Z - OAI.HardSphere.euclideanProject L y) i.succ) < a + δ := by
    have hsym : torusDistance L ((Z - OAI.HardSphere.euclideanProject L y) 0) (Z 0) =
        torusDistance L (Z 0) ((Z - OAI.HardSphere.euclideanProject L y) 0) := by
      simp only [torusDistance, dist_comm]
    change torusDistance L _ _ ≤ _ at h0 h1
    change torusDistance L _ _ ≤ torusDistance L _ _ + torusDistance L _ _ at ht hu
    rw [hsym] at ht
    linarith
  simp only [hf _ ⟨i, hc⟩, smul_zero, Pi.zero_apply]

end SFLean.Full.W.NIX023
