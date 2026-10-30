module

public import SFLean.W.UFK26S.Gaussian

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK26S

open Contrib.BHYP Contrib.HFKA UFK04

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem bridgeSurvivalMass_mem_Icc (G : Set (Euclidean ι))
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    bridgeSurvivalMass G t x y ∈ Icc (0 : ℝ) 1 := by
  let : IsProbabilityMeasure (bridgeCoordinateLaw ι) := by
    unfold bridgeCoordinateLaw
    infer_instance
  exact ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

omit [DecidableEq ι] in
theorem zeroKernel_univ (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t x y =
      (gaussianDensity ι (fun _ => 1) t x y : ℂ) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  simp [euclideanKernel, pathWeight]

theorem zeroKernel_difference_norm (G : Set (Euclidean ι)) (hG : IsOpen G)
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    ‖euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t x y -
      euclideanKernel ι (fun _ => 1) G (fun _ => 0) t x y‖ =
      gaussianDensity ι (fun _ => 1) t x y * (1 - bridgeSurvivalMass G t x y) := by
  have hm := bridgeSurvivalMass_mem_Icc G t x y
  rw [zeroKernel_univ, euclideanKernel, bridgePathWeight_integral G hG t x y]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hden := HFKA03.zero_gaussian_nonneg t x y
  have he : gaussianDensity ι (fun _ => 1) t x y -
      gaussianDensity ι (fun _ => 1) t x y * bridgeSurvivalMass G t x y =
      gaussianDensity ι (fun _ => 1) t x y * (1 - bridgeSurvivalMass G t x y) := by ring
  rw [he, abs_of_nonneg (mul_nonneg hden (sub_nonneg.mpr hm.2))]

omit [DecidableEq ι] in
theorem bridge_exit_near_bound (G K : Set (Euclidean ι)) (hG : IsOpen G)
    {δ : ℝ} (hδ : 0 < δ) (hKG : Metric.cthickening δ K ⊆ G)
    {c C : ℝ}
    (htail : ∀ R : ℝ, 0 ≤ R →
      (bridgeCoordinateLaw ι).real {b | ∃ i, R ≤ ‖b i‖} ≤
        C * Real.exp (-c * R^2))
    (t : Defs.Paths.Duration) (x y : Euclidean ι) (hy : y ∈ K)
    (hxy : ‖x - y‖ ≤ δ / 2) :
    1 - bridgeSurvivalMass G t x y ≤
      C * Real.exp (-(c * δ^2 / (8 * dimensionSize ι^2)) / t.val) := by
  let : IsProbabilityMeasure (bridgeCoordinateLaw ι) := by
    unfold bridgeCoordinateLaw
    infer_instance
  let R := δ / (2 * Real.sqrt (2 * t.val) * dimensionSize ι)
  have hs : 0 < Real.sqrt (2 * t.val) := Real.sqrt_pos.mpr (by linarith [t.property])
  have hd := dimensionSize_pos ι
  have hR : 0 < R := div_pos hδ (by positivity)
  have hscale : Real.sqrt (2 * t.val) * (dimensionSize ι * R) = δ / 2 := by
    dsimp [R]
    field_simp
  have hsub : (bridgeSurvivalEvent G t x y)ᶜ ⊆
      {b : BridgeCoordinates ι | ∃ i, R ≤ ‖b i‖} := by
    intro b hb
    by_contra hn
    apply hb
    intro s
    apply hKG
    apply Metric.mem_cthickening_of_dist_le _ _ _ _ hy
    have hsmall : ∀ i, ‖b i‖ ≤ R := fun i =>
      le_of_lt (lt_of_not_ge (fun hi => hn ⟨i, hi⟩))
    have hbnd := affineBridge_dist_le t x y b hR.le hsmall s
    rw [hscale] at hbnd
    linarith
  have hS : MeasurableSet (bridgeSurvivalEvent G t x y) :=
    (pathStaysIn_isOpen hG).measurableSet.preimage
      (affineBridgePath_continuous t x y).measurable
  have hexp : -c * R^2 = -(c * δ^2 / (8 * dimensionSize ι^2)) / t.val := by
    have hsq := Real.sq_sqrt (by linarith [t.property] : 0 ≤ 2 * t.val)
    dsimp [R]
    rw [div_pow, mul_pow, mul_pow, hsq]
    field_simp
    ring
  change 1 - (bridgeCoordinateLaw ι).real (bridgeSurvivalEvent G t x y) ≤ _
  rw [← probReal_compl_eq_one_sub hS]
  exact ((measureReal_mono hsub).trans (htail R hR.le)).trans_eq (by rw [hexp])

def exitMajorant (ι : Type) [Fintype ι] (δ c C t : ℝ) : ℝ :=
  gaussianPrefactor ι t *
    (C * Real.exp (-(c * δ^2 / (8 * dimensionSize ι^2)) / t) +
      Real.exp (-(δ^2 / 16) / t))

omit [DecidableEq ι] in
theorem exitMajorant_nonneg {δ c C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) :
    0 ≤ exitMajorant ι δ c C t := by
  unfold exitMajorant
  exact mul_nonneg (gaussianPrefactor_nonneg ι ht) (by positivity)

theorem zeroKernel_difference_le (G K : Set (Euclidean ι)) (hG : IsOpen G)
    {δ c C : ℝ} (hδ : 0 < δ) (hKG : Metric.cthickening δ K ⊆ G) (hC : 0 ≤ C)
    (htail : ∀ R : ℝ, 0 ≤ R →
      (bridgeCoordinateLaw ι).real {b | ∃ i, R ≤ ‖b i‖} ≤
        C * Real.exp (-c * R^2))
    (t : Defs.Paths.Duration) (x y : Euclidean ι) (hy : y ∈ K) :
    ‖euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t x y -
      euclideanKernel ι (fun _ => 1) G (fun _ => 0) t x y‖ ≤
        exitMajorant ι δ c C t.val := by
  rw [zeroKernel_difference_norm G hG]
  have hm := bridgeSurvivalMass_mem_Icc G t x y
  have hden := HFKA03.zero_gaussian_nonneg t x y
  have hp := gaussianPrefactor_nonneg ι t.property
  have hnear := gaussianDensity_le_prefactor t x y
  unfold exitMajorant
  by_cases hxy : ‖x - y‖ ≤ δ / 2
  · have htail' := bridge_exit_near_bound G K hG hδ hKG htail t x y hy hxy
    exact (mul_le_mul hnear htail' (sub_nonneg.mpr hm.2) hp).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hp)
  · have hfar := gaussianDensity_le_far t x y (by linarith : 0 ≤ δ / 2)
      (le_of_lt (lt_of_not_ge hxy))
    have he : (δ / 2)^2 / 4 = δ^2 / 16 := by ring
    rw [he] at hfar
    exact (mul_le_of_le_one_right hden (by linarith [hm.1])).trans
      (hfar.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg hC (Real.exp_pos _).le)) hp))

omit [DecidableEq ι] in
theorem exitMajorant_scaled_tendsto {δ c C : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (bufferTime n)⁻¹ * exitMajorant ι δ c C (bufferTime n))
      atTop (𝓝 0) := by
  have hd := dimensionSize_pos ι
  have hfirst := (gaussianPrefactor_exp_tendsto ι
    (show 0 < c * δ^2 / (8 * dimensionSize ι^2) by positivity)).const_mul C
  have hsecond := gaussianPrefactor_exp_tendsto ι (show 0 < δ^2 / 16 by positivity)
  convert hfirst.add hsecond using 1
  · funext n
    unfold exitMajorant
    ring
  · simp

end SFLean.Full.W.UFK26S
