module

public import SFLean.W.AMM10.ExitEvents
public import SFLean.Full.Contrib.AMM10.Iteration

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.W.AMM10
open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM10

theorem exitWeight_measurable (s u : ℝ) (k : ℕ) : Measurable (exitWeight s u k) := by
  apply Measurable.indicator
  · exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (F2SAN005.measurable_exitTime k)))
  · exact measurableSet_le (F2SAN005.measurable_exitTime k) measurable_const

theorem exitWeight_le_split (s u r : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (z : SinglePath) :
    exitWeight s u 1 z ≤
      {w : SinglePath | exitTime w 1 ≤ 1/2 ∧ u*exitTime w 1 ≤ r}.indicator
        (fun _ => (1 : ℝ≥0∞)) z + ENNReal.ofReal (Real.exp (-s*r)) := by
  by_cases hfirst : exitTime z 1 ≤ 1/2
  · by_cases htime : u*exitTime z 1 ≤ r
    · have hw : exitWeight s u 1 z ≤ 1 := by
        simp only [exitWeight, Set.indicator, Set.mem_ofPred_eq, ite_eq_left hfirst]
        apply (ENNReal.ofReal_le_one).mpr
        apply Real.exp_le_one_iff.mpr
        have ht := (F2SAN005.exitTime_mem_time z 1).1
        nlinarith [mul_nonneg (mul_nonneg hs hu) ht]
      simpa only [Set.indicator, Set.mem_ofPred_eq, hfirst, htime, and_self, ite_true] using
        hw.trans (le_self_add : (1 : ℝ≥0∞) ≤ 1 + ENNReal.ofReal (Real.exp (-s*r)))
    · simp only [exitWeight, Set.indicator, Set.mem_ofPred_eq, ite_eq_left hfirst, htime,
        and_false, ite_false, zero_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge htime) hs]
  · simp only [exitWeight, Set.indicator, Set.mem_ofPred_eq, hfirst, false_and, ite_false]
    exact bot_le

theorem single_exit_laplace_split (s u r : ℝ) (y : R3)
    (hs : 0 ≤ s) (hu : 0 < u) :
    exitLaplaceIntegral s u 1 y ≤
      motion u y {z | exitTime z 1 ≤ 1/2 ∧ u*exitTime z 1 ≤ r} +
        ENNReal.ofReal (Real.exp (-s*r)) := by
  have : IsProbabilityMeasure (motion u y) := AFC.motion_probability u y
  have hm : MeasurableSet {z : SinglePath |
      exitTime z 1 ≤ 1/2 ∧ u*exitTime z 1 ≤ r} :=
    (measurableSet_le (F2SAN005.measurable_exitTime 1) measurable_const).inter
      (measurableSet_le (measurable_const.mul (F2SAN005.measurable_exitTime 1)) measurable_const)
  calc
    _ ≤ ∫⁻ z, {w : SinglePath | exitTime w 1 ≤ 1/2 ∧
        u*exitTime w 1 ≤ r}.indicator (fun _ => (1 : ℝ≥0∞)) z +
          ENNReal.ofReal (Real.exp (-s*r)) ∂motion u y :=
      lintegral_mono (exitWeight_le_split s u r hs hu.le)
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator hm), lintegral_indicator_const hm,
        lintegral_const, measure_univ, mul_one, one_mul]

theorem single_exit_laplace (hmax : GaussianMaximumStatement) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ s u y, 0 < s → 0 < u →
      exitLaplaceIntegral s u 1 y ≤ ENNReal.ofReal (A*Real.exp (-b*Real.sqrt s)) := by
  obtain ⟨C, d, hC, hd, htail⟩ := first_exit_cutoff_tail hmax
  let b := min d 1
  have hb : 0 < b := lt_min hd (by norm_num)
  refine ⟨C+1, b, by positivity, hb, ?_⟩
  intro s u y hs hu
  have hr : 0 < (1/Real.sqrt s : ℝ) := by positivity
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq : s*(1/Real.sqrt s) = Real.sqrt s := by
    rw [mul_one_div, div_eq_iff hsqrt.ne', Real.mul_self_sqrt hs.le]
  have hdexp : Real.exp (-d/(1/Real.sqrt s)) ≤ Real.exp (-b*Real.sqrt s) := by
    apply Real.exp_le_exp.mpr
    rw [div_div_eq_mul_div, div_one]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left d 1) hsqrt.le]
  have hsexp : Real.exp (-s*(1/Real.sqrt s)) ≤ Real.exp (-b*Real.sqrt s) := by
    apply Real.exp_le_exp.mpr
    rw [show -s*(1/Real.sqrt s) = -(s*(1/Real.sqrt s)) by ring, hsq]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right d 1) hsqrt.le]
  calc
    _ ≤ motion u y {z | exitTime z 1 ≤ 1/2 ∧ u*exitTime z 1 ≤ 1/Real.sqrt s} +
        ENNReal.ofReal (Real.exp (-s*(1/Real.sqrt s))) :=
      single_exit_laplace_split s u (1/Real.sqrt s) y hs.le hu
    _ ≤ ENNReal.ofReal (C*Real.exp (-d/(1/Real.sqrt s))) +
        ENNReal.ofReal (Real.exp (-s*(1/Real.sqrt s))) :=
      add_le_add (htail u (1/Real.sqrt s) y hu hr) le_rfl
    _ = ENNReal.ofReal (C*Real.exp (-d/(1/Real.sqrt s)) +
        Real.exp (-s*(1/Real.sqrt s))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_left hdexp hC.le]

end SFLean.Full.W.AMM10
