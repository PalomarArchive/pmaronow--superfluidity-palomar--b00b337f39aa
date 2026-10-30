module

public import SFLean.Full.Normal.WeakFoundationNodes
public import OAI.Analysis.HardSphere.Geometry.SqTwiceSqAbs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX033
open SFLean.Full.Operators SFLean.Full.Normal

theorem cutoff_nonneg {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 ≤ cutoff a r :=
  le_min zero_le_one (div_nonneg (le_max_left _ _) ha.le)

theorem cutoff_le_one (a r : ℝ) : cutoff a r ≤ 1 := min_le_left _ _

theorem cutoff_eq_zero {a r : ℝ} (ha : 0 < a) (hr : r ≤ 2 * a) :
    cutoff a r = 0 := by
  simp [cutoff, max_eq_left (sub_nonpos.mpr hr)]

theorem cutoff_eq_one {a r : ℝ} (ha : 0 < a) (hr : 3 * a ≤ r) :
    cutoff a r = 1 := by
  apply min_eq_left
  apply (le_div_iff₀ ha).mpr
  simpa only [one_mul] using
    (show a ≤ r - 2 * a by linarith).trans (le_max_right 0 (r - 2 * a))

theorem cutoff_lipschitz {a : ℝ} (ha : 0 < a) :
    LipschitzWith ⟨a⁻¹, inv_nonneg.mpr ha.le⟩ (cutoff a) := by
  have ht : LipschitzWith 1 (fun r : ℝ => r - 2 * a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_sub_right, le_refl]
  have h : LipschitzWith 1 (fun r : ℝ => max 0 (r - 2 * a)) := ht.const_max 0
  have hdiv : LipschitzWith ⟨a⁻¹, inv_nonneg.mpr ha.le⟩
      (fun r : ℝ => max 0 (r - 2 * a) / a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := h.dist_le_mul x y
    change dist (max 0 (x - 2 * a)) (max 0 (y - 2 * a)) ≤ 1 * dist x y at hh
    change dist (max 0 (x - 2 * a) / a) (max 0 (y - 2 * a) / a) ≤ a⁻¹ * dist x y
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos ha, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul, Real.dist_eq] using hh)
      (inv_nonneg.mpr ha.le)
  exact hdiv.const_min 1

def euclideanProject (N : ℕ) (L : Length) (Y : Ambient N) : Configuration N L :=
  fun j c => (Y (j, c) : AddCircle L.val)

def euclideanCutoff (n : ℕ) (L : Length) (a : ℝ) (i : Fin n) : Ambient (n + 1) → ℝ :=
  fun Y => cutoff a (torusDistance L (euclideanProject (n + 1) L Y 0)
    (euclideanProject (n + 1) L Y i.succ))

theorem torusDistance_as_dist (L : Length) (x y : Torus L) :
    torusDistance L x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) :=
  (PiLp.dist_eq_of_L2 (WithLp.toLp 2 x) (WithLp.toLp 2 y)).symm

theorem distance_pair_change (L : Length) (x y z w : Torus L) :
    dist (torusDistance L x y) (torusDistance L z w) ≤
      torusDistance L x z + torusDistance L y w := by
  simp only [torusDistance_as_dist]
  exact dist_dist_dist_le _ _ _ _

theorem distance_pair_euclidean_lipschitz (n : ℕ) (L : Length) (i : Fin n) :
    LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩
      (fun Y : Ambient (n + 1) => torusDistance L (euclideanProject (n + 1) L Y 0)
        (euclideanProject (n + 1) L Y i.succ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  let d : Fin (n + 1) → ℝ := fun j =>
    torusDistance L (euclideanProject (n + 1) L X j) (euclideanProject (n + 1) L Y j)
  have hd (j) : 0 ≤ d j := Real.sqrt_nonneg _
  have hi : (0 : Fin (n + 1)) ≠ i.succ := Fin.succ_ne_zero i |>.symm
  have hpair : d 0 ^ 2 + d i.succ ^ 2 ≤ dist X Y ^ 2 := by
    calc
      _ = ∑ j ∈ ({0, i.succ} : Finset (Fin (n + 1))), d j ^ 2 := by
        rw [Finset.sum_pair hi]
      _ ≤ ∑ j : Fin (n + 1), d j ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ ≤ dist X Y ^ 2 := OAI.HardSphere.euclideanProject_total_sq L X Y
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hroot : d 0 + d i.succ ≤ Real.sqrt 2 * dist X Y := by
    nlinarith [sq_nonneg (d 0 - d i.succ),
      mul_nonneg (Real.sqrt_nonneg (2 : ℝ)) (dist_nonneg (x := X) (y := Y))]
  exact (distance_pair_change L _ _ _ _).trans hroot

theorem euclideanCutoff_lipschitz (n : ℕ) (L : Length) {a : ℝ}
    (ha : 0 < a) (i : Fin n) :
    LipschitzWith ⟨Real.sqrt 2 / a, div_nonneg (Real.sqrt_nonneg _) ha.le⟩
      (euclideanCutoff n L a i) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have h := ((cutoff_lipschitz ha).comp
    (distance_pair_euclidean_lipschitz n L i)).dist_le_mul X Y
  change dist (euclideanCutoff n L a i X) (euclideanCutoff n L a i Y) ≤
    (a⁻¹ * Real.sqrt 2) * dist X Y at h
  change dist (euclideanCutoff n L a i X) (euclideanCutoff n L a i Y) ≤
    (Real.sqrt 2 / a) * dist X Y
  convert h using 1
  ring

theorem euclideanCutoff_gradient_bound (n : ℕ) (L : Length) {a : ℝ}
    (ha : 0 < a) (i : Fin n) (Y : Ambient (n + 1)) :
    (∑ p, (fderiv ℝ (euclideanCutoff n L a i) Y
      (EuclideanSpace.basisFun (Direction (n + 1)) ℝ p)) ^ 2) ≤ 2 / a ^ 2 := by
  rw [← (EuclideanSpace.basisFun (Direction (n + 1)) ℝ).norm_dual]
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := Y) (euclideanCutoff_lipschitz n L ha i)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) ha.le)).mpr h
  simpa only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hsq

theorem euclideanCutoff_gradient_off_shell (n : ℕ) (L : Length) {a : ℝ}
    (ha : 0 < a) (i : Fin n) (Y : Ambient (n + 1))
    (hY : ¬ (2 * a < torusDistance L (euclideanProject (n + 1) L Y 0)
      (euclideanProject (n + 1) L Y i.succ) ∧
      torusDistance L (euclideanProject (n + 1) L Y 0)
        (euclideanProject (n + 1) L Y i.succ) < 3 * a)) :
    fderiv ℝ (euclideanCutoff n L a i) Y = 0 := by
  by_cases hlow : torusDistance L (euclideanProject (n + 1) L Y 0)
      (euclideanProject (n + 1) L Y i.succ) ≤ 2 * a
  · have hz : euclideanCutoff n L a i Y = 0 := cutoff_eq_zero ha hlow
    apply IsLocalMin.fderiv_eq_zero
    exact Filter.Eventually.of_forall fun Z => by
      rw [hz]
      exact cutoff_nonneg ha _
  · have hone : euclideanCutoff n L a i Y = 1 :=
      cutoff_eq_one ha (le_of_not_gt (fun hu => hY ⟨lt_of_not_ge hlow, hu⟩))
    apply IsLocalMax.fderiv_eq_zero
    exact Filter.Eventually.of_forall fun Z => by
      rw [hone]
      exact cutoff_le_one _ _

end SFLean.Full.W.NIX033
