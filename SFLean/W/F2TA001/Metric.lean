module

public import OAI.Analysis.HardSphere.Geometry.SqTwiceSqAbs

@[expose] public section

noncomputable section
open Classical Set
open scoped BigOperators NNReal

namespace SFLean.Full.W.F2TA001

open OAI.HardSphere

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [MetricSpace E]

lemma nearest_exists (X : ι → E) (i : ι) :
    ∃ k : ι, k ≠ i ∧ ∀ l : ι, l ≠ i → dist (X i) (X k) ≤ dist (X i) (X l) := by
  obtain ⟨k, hk, hm⟩ := (Finset.univ.erase i).exists_min_image
    (fun k => dist (X i) (X k)) (otherLabels_nonempty i)
  exact ⟨k, (Finset.mem_erase.mp hk).1,
    fun l hl => hm l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)⟩

def nearLabel (X : ι → E) (i : ι) : ι := Classical.choose (nearest_exists X i)

def nearRadius (X : ι → E) (i : ι) : ℝ := dist (X i) (X (nearLabel X i))

lemma nearLabel_ne (X : ι → E) (i : ι) : nearLabel X i ≠ i :=
  (Classical.choose_spec (nearest_exists X i)).1

lemma nearRadius_le (X : ι → E) (i k : ι) (hk : k ≠ i) :
    nearRadius X i ≤ dist (X i) (X k) :=
  (Classical.choose_spec (nearest_exists X i)).2 k hk

lemma nearRadius_nonneg (X : ι → E) (i : ι) : 0 ≤ nearRadius X i := dist_nonneg

lemma nearRadius_inf (X : ι → E) (i : ι) :
    nearRadius X i = (Finset.univ.erase i).inf' (otherLabels_nonempty i)
      (fun k => dist (X i) (X k)) := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro k hk
    exact nearRadius_le X i k (Finset.mem_erase.mp hk).1
  · exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨nearLabel_ne X i, Finset.mem_univ _⟩)

lemma nearRadius_continuous (i : ι) : Continuous (fun X : ι → E => nearRadius X i) := by
  simp_rw [nearRadius_inf]
  apply Continuous.finset_inf'_apply
  intro k _
  exact (continuous_apply i).dist (continuous_apply k)

lemma nearRadius_sub_le (X Y : ι → E) (i : ι) :
    nearRadius Y i - nearRadius X i ≤
      dist (X i) (Y i) + dist (X (nearLabel X i)) (Y (nearLabel X i)) := by
  have hm := nearRadius_le Y i (nearLabel X i) (nearLabel_ne X i)
  have h₁ := dist_triangle (Y i) (X i) (Y (nearLabel X i))
  have h₂ := dist_triangle (X i) (X (nearLabel X i)) (Y (nearLabel X i))
  rw [dist_comm (Y i) (X i)] at h₁
  dsimp [nearRadius] at hm ⊢
  linarith only [hm, h₁, h₂]

lemma near_motion_injective
    (hcard : ∀ X : ι → E, Function.Injective X → ∀ k,
      (Finset.univ.filter (fun i => nearLabel X i = k)).card ≤ 125)
    (X Y : ι → E) (hX : Function.Injective X) (hY : Function.Injective Y) :
    (∑ i, (nearRadius Y i - nearRadius X i)^2) ≤ 502 * ∑ i, dist (X i) (Y i)^2 := by
  let δ : ι → ℝ := fun i => dist (X i) (Y i)
  have hδ (i : ι) : 0 ≤ δ i := dist_nonneg
  have hpoint (i : ι) : (nearRadius Y i - nearRadius X i)^2 ≤
      2*(δ i)^2 + 2*(δ (nearLabel X i))^2 + 2*(δ (nearLabel Y i))^2 := by
    have hp := nearRadius_sub_le X Y i
    have hm := nearRadius_sub_le Y X i
    simp only [dist_comm (Y _) (X _)] at hm
    change nearRadius Y i - nearRadius X i ≤ δ i + δ (nearLabel X i) at hp
    change nearRadius X i - nearRadius Y i ≤ δ i + δ (nearLabel Y i) at hm
    by_cases h : 0 ≤ nearRadius Y i - nearRadius X i
    · have hh := (sq_le_sq₀ h (add_nonneg (hδ i) (hδ _))).mpr hp
      nlinarith only [hh, sq_nonneg (δ i - δ (nearLabel X i)), sq_nonneg (δ (nearLabel Y i))]
    · have h' : 0 ≤ nearRadius X i - nearRadius Y i := by linarith only [h]
      have hh := (sq_le_sq₀ h' (add_nonneg (hδ i) (hδ _))).mpr hm
      nlinarith only [hh, sq_nonneg (δ i - δ (nearLabel Y i)), sq_nonneg (δ (nearLabel X i))]
  have hSX := finite_fiber_sum_le (nearLabel X) (fun i => (δ i)^2) 125
    (fun _ => sq_nonneg _) (hcard X hX)
  have hSY := finite_fiber_sum_le (nearLabel Y) (fun i => (δ i)^2) 125
    (fun _ => sq_nonneg _) (hcard Y hY)
  calc
    _ ≤ ∑ i, (2*(δ i)^2 + 2*(δ (nearLabel X i))^2 + 2*(δ (nearLabel Y i))^2) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = 2*(∑ i, (δ i)^2) + 2*(∑ i, (δ (nearLabel X i))^2) +
        2*(∑ i, (δ (nearLabel Y i))^2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 502 * ∑ i, (δ i)^2 := by norm_num at hSX hSY; linarith only [hSX, hSY]

lemma near_motion [PerfectSpace E]
    (hcard : ∀ X : ι → E, Function.Injective X → ∀ k,
      (Finset.univ.filter (fun i => nearLabel X i = k)).card ≤ 125)
    (X Y : ι → E) :
    (∑ i, (nearRadius Y i - nearRadius X i)^2) ≤ 502 * ∑ i, dist (X i) (Y i)^2 := by
  let S : Set (ι → E) := {X | Function.Injective X}
  have hd : Dense (S ×ˢ S) := dense_injective_configurations.prod dense_injective_configurations
  have hc : IsClosed {p : (ι → E) × (ι → E) |
      (∑ i, (nearRadius p.2 i - nearRadius p.1 i)^2) ≤
        502 * ∑ i, dist (p.1 i) (p.2 i)^2} := by
    apply isClosed_le
    · exact continuous_finsetSum _ (fun i _ =>
        (((nearRadius_continuous i).comp continuous_snd).sub
          ((nearRadius_continuous i).comp continuous_fst)).pow 2)
    · fun_prop
  exact closure_minimal (fun p hp => near_motion_injective hcard p.1 p.2 hp.1 hp.2) hc (hd (X,Y))

def amplitude (S : Set E) (s : ℝ) (X : ι → E) (i : ι) : ℝ :=
  closeRamp (6 - Metric.infDist (X i) S) * closeRamp (2 - nearRadius X i / s)

def rootProfile (S : Set E) (s : ℝ) (X : ι → E) : ℝ :=
  ‖(WithLp.toLp 2 (amplitude S s X) : EuclideanSpace ℝ ι)‖

lemma rootProfile_sq (S : Set E) (s : ℝ) (X : ι → E) :
    rootProfile S s X ^ 2 = ∑ i, amplitude S s X i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

lemma amplitude_bounds (S : Set E) (s : ℝ) (X : ι → E) (i : ι) :
    0 ≤ amplitude S s X i ∧ amplitude S s X i ≤ 1 := by
  exact ⟨mul_nonneg (closeRamp_nonneg _) (closeRamp_nonneg _),
    (mul_le_of_le_one_left (closeRamp_nonneg _) (closeRamp_le_one _)).trans (closeRamp_le_one _)⟩

lemma amplitude_sub_le (S : Set E) {s : ℝ} (hs : 0 < s) (X Y : ι → E) (i : ι) :
    |amplitude S s Y i - amplitude S s X i| ≤
      dist (X i) (Y i) + |nearRadius Y i - nearRadius X i| / s := by
  unfold amplitude
  apply (unit_product_sub_le (closeRamp_nonneg _) (closeRamp_nonneg _)
    (closeRamp_nonneg _) (closeRamp_nonneg _) (closeRamp_le_one _) (closeRamp_le_one _)
    (closeRamp_le_one _) (closeRamp_le_one _)).trans
  apply add_le_add
  · apply (closeRamp_sub_le _ _).trans
    have h := (Metric.lipschitz_infDist_pt S).dist_le_mul (X i) (Y i)
    simpa [Real.dist_eq, abs_sub_comm, sub_sub_sub_cancel_left] using h
  · apply (closeRamp_sub_le _ _).trans_eq
    rw [show (2 - nearRadius Y i/s) - (2 - nearRadius X i/s) =
      -(nearRadius Y i - nearRadius X i)/s by ring, abs_div, abs_neg, abs_of_pos hs]

lemma rootProfile_motion
    (hmotion : ∀ X Y : ι → E,
      (∑ i, (nearRadius Y i - nearRadius X i)^2) ≤ 502 * ∑ i, dist (X i) (Y i)^2)
    (S : Set E) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (X Y : ι → E) :
    |rootProfile S s Y - rootProfile S s X| ≤
      (32/s) * Real.sqrt (∑ i, dist (X i) (Y i)^2) := by
  have hp (i : ι) := sq_le_twice_sq_of_abs_le (amplitude_sub_le S hs X Y i)
  simp only [div_pow, sq_abs] at hp
  have hn := hmotion X Y
  have hsum : (∑ i, (amplitude S s Y i - amplitude S s X i)^2) ≤
      (2 + 1004/s^2) * ∑ i, dist (X i) (Y i)^2 := by
    calc
      _ ≤ ∑ i, (2*dist (X i) (Y i)^2 + 2*((nearRadius Y i - nearRadius X i)^2/s^2)) :=
        Finset.sum_le_sum (fun i _ => hp i)
      _ = 2*(∑ i, dist (X i) (Y i)^2) + (2/s^2)*∑ i, (nearRadius Y i - nearRadius X i)^2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_div_assoc, div_mul_eq_mul_div]
      _ ≤ 2*(∑ i, dist (X i) (Y i)^2) + (2/s^2)*(502*∑ i, dist (X i) (Y i)^2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hn (by positivity)) _
      _ = _ := by ring
  have hh := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg
    ((WithLp.toLp 2 (amplitude S s Y) : EuclideanSpace ℝ ι) - WithLp.toLp 2 (amplitude S s X)))).mpr
      (abs_norm_sub_norm_le (WithLp.toLp 2 (amplitude S s Y) : EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (amplitude S s X)))
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq] at hh
  have hd : 0 ≤ ∑ i, dist (X i) (Y i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs2 : s^2 ≤ 1 := by nlinarith only [hs1, hs]
  have hC : 2 + 1004/s^2 ≤ (32/s)^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
    field_simp
    nlinarith only [hs2]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hd]
  exact hh.trans (hsum.trans (mul_le_mul_of_nonneg_right hC hd))

lemma nearRadius_permute (π : Equiv.Perm ι) (X : ι → E) (i : ι) :
    nearRadius (fun k => X (π k)) i = nearRadius X (π i) := by
  apply le_antisymm
  · have hk : π.symm (nearLabel X (π i)) ≠ i := by
      intro h
      have := congrArg π h
      simp only [Equiv.apply_symm_apply] at this
      exact nearLabel_ne X (π i) this
    simpa only [Equiv.apply_symm_apply, nearRadius] using
      nearRadius_le (fun k => X (π k)) i (π.symm (nearLabel X (π i))) hk
  · exact nearRadius_le X (π i) (π (nearLabel (fun k => X (π k)) i))
      (fun h => nearLabel_ne (fun k => X (π k)) i (π.injective h))

lemma rootProfile_permute (π : Equiv.Perm ι) (S : Set E) (s : ℝ) (X : ι → E) :
    rootProfile S s (fun k => X (π k)) = rootProfile S s X := by
  have hh : rootProfile S s (fun k => X (π k)) ^ 2 = rootProfile S s X ^ 2 := by
    simp only [rootProfile_sq, amplitude, nearRadius_permute]
    exact Equiv.sum_comp π (fun i =>
      (closeRamp (6 - Metric.infDist (X i) S) * closeRamp (2 - nearRadius X i / s))^2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

lemma rootProfile_sq_le (S : Set E) (s : ℝ) (X : ι → E) :
    rootProfile S s X ^ 2 ≤ Fintype.card ι := by
  rw [rootProfile_sq]
  calc
    _ ≤ ∑ _ : ι, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := amplitude_bounds S s X i
      nlinarith only [h.1, h.2]
    _ = _ := by simp

end SFLean.Full.W.F2TA001
