module

public import SFLean.Full.NCRI.GeometryNodes
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section

noncomputable section
open Set hiding center
open scoped BigOperators Pointwise

namespace SFLean.Full.W.LNX026

open SFLean.Full.NCRI

theorem center_mem_cell (v : Cell) : center v ∈ cell v := by
  intro c
  norm_num [center]

theorem norm_le_sqrt_three_mul {z : R3} {a : ℝ} (ha : 0 ≤ a)
    (hz : ∀ c, |z c| ≤ a) : ‖z‖ ≤ Real.sqrt 3 * a := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) ha, ?_⟩
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum : (∑ c : Fin 3, ‖z c‖ ^ 2) ≤ ∑ _c : Fin 3, a ^ 2 := by
    apply Finset.sum_le_sum
    intro c hc
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hz c) 2
  simpa [mul_pow, hs] using hsum

theorem innerRegion_dist_midpoint (v : Cell) (H : ℕ) {z : R3}
    (hz : z ∈ innerRegion v H) :
    dist z (center v + (((H : ℝ)-1)/2) •
      (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ)))) ≤ Real.sqrt 3 * H / 2 := by
  rcases mem_iUnion.mp hz with ⟨w, hz⟩
  rcases mem_iUnion.mp hz with ⟨hw, hz⟩
  unfold innerCells at hw
  rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
  have hcoord : ∀ c : Fin 3,
      |(z - (center v + (((H : ℝ)-1)/2) •
        (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))))) c| ≤ (H : ℝ)/2 := by
    intro c
    have hc := hz c
    have hu0 : 0 ≤ (u c : ℝ) := by positivity
    have huH : (u c : ℝ) + 1 ≤ (H : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (u c).isLt
    change |z c - ((v c : ℝ) + (((H : ℝ)-1)/2) * 1)| ≤ (H : ℝ)/2
    simp only [Int.cast_add, Int.cast_natCast] at hc
    exact abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  simpa [dist_eq_norm, mul_div_assoc] using
    norm_le_sqrt_three_mul (by positivity : 0 ≤ (H : ℝ)/2) hcoord

theorem height_radius_margin (R : ℝ) (K : ℕ) (h20 : 20 ≤ R*(K : ℝ)) :
    Real.sqrt 3 * (height R K : ℝ)/2 + Real.sqrt 3/2 < R*(K : ℝ) := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have hs2 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have ht : (2 : ℝ) ≤ 2*R*(K : ℝ)/Real.sqrt 3 := by
    rw [le_div_iff₀ hs]
    nlinarith
  have hf : 2 ≤ ⌊2*R*(K : ℝ)/Real.sqrt 3⌋₊ := Nat.le_floor ht
  have hheight : (height R K : ℝ) + 2 ≤ 2*R*(K : ℝ)/Real.sqrt 3 := by
    unfold height
    rw [Nat.cast_sub hf]
    norm_num only [Nat.cast_ofNat]
    linarith [Nat.floor_le (show 0 ≤ 2*R*(K : ℝ)/Real.sqrt 3 by linarith)]
  have hmul := (le_div_iff₀ hs).mp hheight
  nlinarith

theorem CubeRadiusStatement_holds : SFLean.Full.NCRI.CubeRadiusStatement := by
  intro x R K v _hR h20 hnearest z hz
  apply Metric.mem_ball.mpr
  have hcube := innerRegion_dist_midpoint v (height R K) hz
  have htriangle := dist_triangle z
    (center v + (((height R K : ℝ)-1)/2) •
      (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ)))) ((K : ℝ) • x)
  linarith [height_radius_margin R K h20]

theorem dilate_closedBall (Ω : Set R3) (x : R3) (R : ℝ) (K : LatticeScale)
    (hball : Metric.closedBall x (2*R) ⊆ Ω) :
    Metric.closedBall ((K.val : ℝ) • x) (2*R*K.val) ⊆ dilate (latticeLength K) Ω := by
  have hK : (K.val : ℝ) ≠ 0 := by exact_mod_cast K.property.ne'
  have hKnonneg : (0 : ℝ) ≤ (K.val : ℝ) := Nat.cast_nonneg _
  have hb : Metric.closedBall ((K.val : ℝ) • x) (2*R*K.val) =
      (K.val : ℝ) • Metric.closedBall x (2*R) := by
    rw [smul_closedBall' hK]
    simp only [Real.norm_eq_abs, abs_of_nonneg hKnonneg]
    congr 1
    ring
  rw [hb]
  exact Set.image_mono hball

theorem ball_point_depth {U : Set R3} {p z : R3} {r : ℝ}
    (hz : dist z p < r) (hball : Metric.closedBall p (2*r) ⊆ U) :
    z ∈ U ∧ ∀ y ∈ Uᶜ, r ≤ dist z y := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz
  refine ⟨hball (Metric.mem_closedBall.mpr (by linarith)), ?_⟩
  intro y hy
  by_contra h
  have hlt : dist z y < r := lt_of_not_ge h
  have hd := dist_triangle y z p
  have hyball : y ∈ Metric.closedBall p (2*r) := by
    apply Metric.mem_closedBall.mpr
    rw [dist_comm y z] at hd
    linarith
  exact hy (hball hyball)

theorem CubeDepthStatement_holds : SFLean.Full.NCRI.CubeDepthStatement := by
  intro Ω x R K v _hR hball hregion w hw
  have hc : center w ∈ innerRegion v (height R K.val) :=
    mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, center_mem_cell w⟩⟩
  have hz := Metric.mem_ball.mp (hregion hc)
  exact ball_point_depth hz (by simpa only [mul_assoc] using dilate_closedBall Ω x R K hball)

end SFLean.Full.W.LNX026
