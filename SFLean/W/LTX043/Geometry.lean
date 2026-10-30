module

public import SFLean.Full.Torus.MassNodes
public import SFLean.Full.Defs.Paths.LiftNodes

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace SFLean.Full.W.LTX043

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem torus_distance_triangle (L : Length) (x y z : Torus L) :
    torusDistance L x z ≤ torusDistance L x y + torusDistance L y z := by
  simpa only [PiLp.dist_eq_of_L2, torusDistance] using
    dist_triangle (WithLp.toLp 2 x) (WithLp.toLp 2 y) (WithLp.toLp 2 z)

theorem torus_coordinate_le (L : Length) (x y : Torus L) (c : Fin 3) :
    dist (x c) (y c) ≤ torusDistance L x y := by
  simpa only [PiLp.dist_eq_of_L2, torusDistance] using
    PiLp.dist_apply_le (WithLp.toLp 2 x) (WithLp.toLp 2 y) c

theorem torus_project_le (L : Length) (x y : R3) :
    torusDistance L (project L x) (project L y) ≤ ‖x-y‖ := by
  rw [torusDistance, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro c _
  apply pow_le_pow_left₀ dist_nonneg
  change dist (x c : AddCircle L.val) (y c : AddCircle L.val) ≤ ‖(x-y) c‖
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem torus_distance_comm (L : Length) (x y : Torus L) :
    torusDistance L x y = torusDistance L y x := by
  simp only [torusDistance, dist_comm]

theorem in_cell_distance_le_one (p : SlabParams) (v : Cell p)
    (x : Torus (side p)) (hx : inCell p v x) :
    torusDistance (side p) x (project (side p) (cellCenter p v)) ≤ 1 := by
  have hcoord (c : Fin 3) :
      dist (x c) (project (side p) (cellCenter p v) c) ≤ (1/2 : ℝ) := by
    obtain ⟨u, hu, he⟩ := hx c
    change dist (x c) (((v c).val : ℝ) : AddCircle (side p).val) ≤ _
    rw [he, dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left]
    exact (QuotientAddGroup.norm_mk_le_norm (m := u)).trans
      (by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hu.1, hu.2.le⟩)
  unfold torusDistance
  apply (Real.sqrt_le_iff).2
  refine ⟨by norm_num, ?_⟩
  calc
    _ ≤ ∑ _c : Fin 3, (1/2 : ℝ)^2 := Finset.sum_le_sum fun c _ =>
      pow_le_pow_left₀ dist_nonneg (hcoord c) 2
    _ ≤ 1^2 := by norm_num

theorem lift_projects (p : SlabParams) (ω : RowPath p) (s : Time) :
    project (side p) (lift p ω s) = ω s := by
  exact funext (Classical.epsilon_spec (lift_exists (side p) ω) s)

theorem circle_periodic_lower (K : ℝ) (hK : 0 < K) (x : ℝ) :
    min |x| (K - |x|) ≤ ‖(x : AddCircle K)‖ := by
  rw [AddCircle.norm_eq]
  let k : ℤ := round (K⁻¹ * x)
  change min |x| (K - |x|) ≤ |x - (k : ℝ)*K|
  by_cases hk : k = 0
  · simp only [hk, Int.cast_zero, zero_mul, sub_zero]
    exact min_le_left _ _
  · have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hb := abs_sub_abs_le_abs_sub ((k : ℝ)*K) x
    rw [abs_mul, abs_of_pos hK, abs_sub_comm] at hb
    exact (min_le_right _ _).trans (by nlinarith)

theorem fin_periodic_distance_le (K : ℕ+) (v w : Fin K.val) :
    ((min (Nat.dist v.val w.val) (K.val - Nat.dist v.val w.val) : ℕ) : ℝ) ≤
      dist ((v.val : ℝ) : AddCircle (K.val : ℝ))
        ((w.val : ℝ) : AddCircle (K.val : ℝ)) := by
  have hdist : (Nat.dist v.val w.val : ℝ) = |(v.val : ℝ) - w.val| := by
    rcases le_total v.val w.val with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      ring
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  have hle : Nat.dist v.val w.val ≤ K.val := by
    have := v.isLt
    have := w.isLt
    unfold Nat.dist
    omega
  rw [Nat.cast_min, Nat.cast_sub hle, hdist, dist_eq_norm, ← AddCircle.coe_sub]
  exact circle_periodic_lower _ (Nat.cast_pos.mpr K.property) _

theorem distant_cell_coordinate (p : SlabParams) (v w : Cell p)
    (hvw : 123 < cellDist p v w) :
    ∃ c : Fin 3,
      (123 : ℝ) < dist (project (side p) (cellCenter p v) c)
        (project (side p) (cellCenter p w) c) := by
  obtain ⟨c, _, hc⟩ := Finset.lt_sup_iff.mp hvw
  refine ⟨c, ?_⟩
  apply lt_of_lt_of_le ?_ (fin_periodic_distance_le p.K (v c) (w c))
  exact_mod_cast hc

end SFLean.Full.W.LTX043
