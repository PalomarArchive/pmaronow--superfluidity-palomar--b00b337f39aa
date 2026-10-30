module

public import SFLean.W.ENW016.Scalar

@[expose] public section

namespace SFLean.Full.W.ENW016

noncomputable section

open SFLean.Full.Entropy Filter
open scoped BigOperators Topology ENNReal

theorem scalarRelative_add_le {p q e : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e) :
    scalarRelative (p + e) (q + e) ≤ scalarRelative p q := by
  by_cases hq0 : q = 0
  · subst q
    by_cases hp0 : p = 0
    · simp [hp0, scalarRelative_self]
    · simp [scalarRelative, hp0]
  have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  have hqe : 0 < q + e := add_pos_of_pos_of_nonneg hqpos he
  by_cases hp0 : p = 0
  · subst p
    by_cases he0 : e = 0
    · simp [he0]
    have hepos : 0 < e := lt_of_le_of_ne he (Ne.symm he0)
    rw [zero_add, scalarRelative_of_pos_right hqe]
    simp only [scalarRelative, ↓reduceIte]
    apply ENNReal.ofReal_le_ofReal
    have hl : Real.log e ≤ Real.log (q + e) := Real.log_le_log hepos (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hl he]
  have hppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hpe : 0 < p + e := add_pos_of_pos_of_nonneg hppos he
  have hweights : q / (q + e) + e / (q + e) = 1 := by field_simp
  have hj := Real.convexOn_mul_log.2 (div_nonneg hp hq) (by simp : (1 : ℝ) ∈ Set.Ici 0)
    (div_nonneg hq hqe.le) (div_nonneg he hqe.le) hweights
  have harg : q / (q + e) * (p / q) + e / (q + e) * 1 = (p + e) / (q + e) := by
    field_simp
  simp only [smul_eq_mul, harg, Real.log_one, mul_zero, add_zero] at hj
  have hj' := mul_le_mul_of_nonneg_left hj hqe.le
  have hleft : (q + e) * ((p + e) / (q + e) * Real.log ((p + e) / (q + e))) =
      (p + e) * Real.log ((p + e) / (q + e)) := by field_simp
  have hright : (q + e) * (q / (q + e) * (p / q * Real.log (p / q))) =
      p * Real.log (p / q) := by field_simp
  rw [hleft, hright] at hj'
  simp only [scalarRelative, hp0, hq0, hpe.ne', hqe.ne', ↓reduceIte]
  apply ENNReal.ofReal_le_ofReal
  linarith

theorem tsum_scalarRelative_eq_liminf {I : Type*} (w p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∑' i, ENNReal.ofReal (w i) * scalarRelative (p i) (q i)) =
      liminf (fun n : ℕ => ∑' i, ENNReal.ofReal (w i) *
        scalarRelative (p i + 1 / (n + 1)) (q i + 1 / (n + 1))) atTop := by
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    have hl : Tendsto (fun n : ℕ => ∑ i ∈ s, ENNReal.ofReal (w i) *
        scalarRelative (p i + 1 / (n + 1)) (q i + 1 / (n + 1))) atTop
        (𝓝 (∑ i ∈ s, ENNReal.ofReal (w i) * scalarRelative (p i) (q i))) := by
      apply tendsto_finsetSum
      intro i _
      exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _ |>.comp
        (tendsto_scalarRelative_add tendsto_one_div_add_atTop_nhds_zero_nat
          (Eventually.of_forall (fun n => by positivity)) (hp i) (hq i))
    rw [← hl.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun _ => ENNReal.sum_le_tsum s)
  · apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    apply ENNReal.tsum_le_tsum
    intro i
    exact mul_le_mul le_rfl (scalarRelative_add_le (hp i) (hq i) (by positivity)) bot_le bot_le

end

end SFLean.Full.W.ENW016
