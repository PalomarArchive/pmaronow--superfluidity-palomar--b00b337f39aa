module

public import SFLean.Full.Torus.MassNodes

@[expose] public section

noncomputable section

open Set
open SFLean.Full.Defs.Paths SFLean.Full.Torus

namespace SFLean.Full.W.LTX042

theorem circle_dist_of_small_difference (L : Length) (x y : ℝ)
    (h : |x - y| ≤ L.val / 2) :
    dist (x : AddCircle L.val) (y : AddCircle L.val) = |x - y| := by
  have he := (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr
    (show |x - y| ≤ |L.val| / 2 by
      simpa only [abs_of_pos L.property] using h)
  simpa only [AddCircle.coe_sub, dist_eq_norm] using he

theorem torus_distance_of_small_difference (L : Length) (x y : R3)
    (h : ‖x - y‖ ≤ L.val / 2) :
    torusDistance L (project L x) (project L y) = ‖x - y‖ := by
  unfold torusDistance
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have hc' : |x c - y c| ≤ L.val / 2 :=
    (PiLp.norm_apply_le (x - y) c).trans h
  rw [show dist (project L x c) (project L y c) = |x c - y c| from
    circle_dist_of_small_difference L (x c) (y c) hc']
  simp

theorem LocalChartStatement_holds : SFLean.Full.Torus.LocalChartStatement := by
  intro p hp v
  have hK : (2000 : ℝ) ≤ (side p).val := by
    exact (show (2000 : ℝ) ≤ (p.K.val : ℝ) from Nat.cast_le.mpr hp.2.2.1)
  have hd (x : R3) (hx : x ∈ Metric.closedBall (cellCenter p v) 400)
      (y : R3) (hy : y ∈ Metric.closedBall (cellCenter p v) 400) :
      torusDistance (side p) (project (side p) x) (project (side p) y) = ‖x-y‖ := by
    have hx' : ‖x-cellCenter p v‖ ≤ 400 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hy' : ‖y-cellCenter p v‖ ≤ 400 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have ht := norm_add_le (x-cellCenter p v) (cellCenter p v-y)
    rw [sub_add_sub_cancel, norm_sub_rev (cellCenter p v) y] at ht
    apply torus_distance_of_small_difference
    linarith
  refine ⟨?_, hd⟩
  intro x hx y hy he
  have hz := hd x hx y hy
  rw [he] at hz
  have hzero : torusDistance (side p) (project (side p) y) (project (side p) y) = 0 := by
    simp [torusDistance]
  rw [hzero] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp hz.symm)

end SFLean.Full.W.LTX042
