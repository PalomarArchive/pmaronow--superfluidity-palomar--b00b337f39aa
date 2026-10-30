module

public import SFLean.W.LNX014.BridgeAdapter

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.LNX014

open SFLean.Full.NCRI

theorem coordinates_norm_le (x : R3) : ‖WithLp.ofLp x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  exact PiLp.norm_apply_le x

theorem coordinateCell_center_bound {v : Cell} {u : Fin 3 → ℝ}
    (hu : u ∈ coordinateCell v) : ‖u-WithLp.ofLp (center v)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have hj := hu j (mem_univ j)
  change ‖u j-(v j : ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hj.1, hj.2]

theorem cell_center_bound {v : Cell} {y : R3} (hy : y ∈ cell v) :
    ‖WithLp.ofLp y-WithLp.ofLp (center v)‖ ≤ 1 := by
  apply coordinateCell_center_bound
  rw [← coordinateCell_preimage] at hy
  exact hy

theorem target_center_bound {v w : Cell} (hvw : target v w) :
    ‖WithLp.ofLp (center w)-WithLp.ofLp (center v)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rcases hvw with rfl | ⟨k, h | h⟩
  · simp
  · subst w
    change |((v j + if j = k then 1 else 0 : ℤ) : ℝ)-(v j : ℝ)| ≤ 1
    split_ifs <;> norm_num
  · subst w
    change |((v j - if j = k then 1 else 0 : ℤ) : ℝ)-(v j : ℝ)| ≤ 1
    split_ifs <;> norm_num

theorem targetCell_bound {v w : Cell} (hvw : target v w) {u : Fin 3 → ℝ}
    (hu : u ∈ coordinateCell w) : ‖u-WithLp.ofLp (center v)‖ ≤ 3 := by
  have h := norm_sub_le_norm_sub_add_norm_sub u
    (WithLp.ofLp (center w)) (WithLp.ofLp (center v))
  linarith [coordinateCell_center_bound hu, target_center_bound hvw]

theorem targetCell_start_bound {v w : Cell} (hvw : target v w) {y : R3}
    (hy : y ∈ cell v) {u : Fin 3 → ℝ} (hu : u ∈ coordinateCell w) :
    ‖u-WithLp.ofLp y‖ ≤ 13 := by
  have h := norm_sub_le_norm_sub_add_norm_sub u
    (WithLp.ofLp (center v)) (WithLp.ofLp y)
  have hyv := cell_center_bound hy
  rw [norm_sub_rev (WithLp.ofLp y)] at hyv
  linarith [targetCell_bound hvw hu]

theorem targetCell_end_bound {v w : Cell} (hvw : target v w) {z : R3}
    (hz : dist z (center v) ≤ 3) {u : Fin 3 → ℝ} (hu : u ∈ coordinateCell w) :
    ‖u-WithLp.ofLp z‖ ≤ 13 := by
  have hzv : ‖WithLp.ofLp z-WithLp.ofLp (center v)‖ ≤ 3 :=
    (coordinates_norm_le (z-center v)).trans hz
  rw [norm_sub_rev (WithLp.ofLp z)] at hzv
  have h := norm_sub_le_norm_sub_add_norm_sub u
    (WithLp.ofLp (center v)) (WithLp.ofLp z)
  linarith [targetCell_bound hvw hu]

end SFLean.Full.W.LNX014
