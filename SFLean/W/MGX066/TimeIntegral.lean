module

public import SFLean.W.MGX066.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX066
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem continuous_clampTime : Continuous clampTime := by
  unfold clampTime
  fun_prop

theorem clampTime_eq (u : Paths.Time) : clampTime u.val = u := by
  apply Subtype.ext
  simp [clampTime, max_eq_right u.property.1, min_eq_right u.property.2]

theorem timeLaw_probability : IsProbabilityMeasure timeLaw := by
  constructor
  rw [timeLaw, Measure.map_apply continuous_clampTime.measurable MeasurableSet.univ]
  simp [SFLean.Full.W.OPW001.realLebesgue_eq]

theorem time_integral_eq_interval (f : Paths.Time → ℝ) (hf : Measurable f) :
    (∫ u, f u ∂timeLaw) =
      ∫ r in (0 : ℝ)..1, f (clampTime r) ∂Operators.realLebesgue := by
  rw [timeLaw, integral_map continuous_clampTime.measurable.aemeasurable
    hf.aestronglyMeasurable, SFLean.Full.W.OPW001.realLebesgue_eq,
    intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]

theorem time_integral_split (s t : Duration) (f : Paths.Time → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ u, ‖f u‖ ≤ B) :
    (s.val + t.val) * (∫ u, f u ∂timeLaw) =
      s.val * (∫ u, f (Paths.prefixTime s t u) ∂timeLaw) +
      t.val * (∫ u, f (Paths.suffixTime s t u) ∂timeLaw) := by
  let a : ℝ := s.val / (s.val + t.val)
  let b : ℝ := t.val / (s.val + t.val)
  let F : ℝ → ℝ := fun r => f (clampTime r)
  have hsum := add_pos s.property t.property
  have ha : 0 < a := div_pos s.property hsum
  have hb : 0 < b := div_pos t.property hsum
  have hab : a + b = 1 := by dsimp [a, b]; field_simp
  have ha1 : a ≤ 1 := by linarith
  have hmF : Measurable F := hf.comp continuous_clampTime.measurable
  have hi : IntervalIntegrable F (Operators.realLebesgue) 0 1 := by
    rw [SFLean.Full.W.OPW001.realLebesgue_eq,
      intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact Integrable.of_bound hmF.aestronglyMeasurable B (ae_of_all _ fun r => hB _)
  have hi' : IntervalIntegrable F MeasureTheory.volume 0 1 := by
    simpa only [SFLean.Full.W.OPW001.realLebesgue_eq] using hi
  have hp : Measurable (Paths.prefixTime s t) := by unfold Paths.prefixTime; fun_prop
  have ht : Measurable (Paths.suffixTime s t) := by unfold Paths.suffixTime; fun_prop
  rw [time_integral_eq_interval f hf,
    time_integral_eq_interval (fun u => f (Paths.prefixTime s t u)) (hf.comp hp),
    time_integral_eq_interval (fun u => f (Paths.suffixTime s t u)) (hf.comp ht)]
  have he₁ : (∫ r in (0 : ℝ)..1, f (Paths.prefixTime s t (clampTime r))
      ∂Operators.realLebesgue) =
      ∫ r in (0 : ℝ)..1, F (a*r) ∂Operators.realLebesgue := by
    rw [SFLean.Full.W.OPW001.realLebesgue_eq]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have hr' : clampTime r = (⟨r, hr⟩ : Paths.Time) := by
      simpa only using clampTime_eq (⟨r, hr⟩ : Paths.Time)
    change f (Paths.prefixTime s t (clampTime r)) = f (clampTime (a*r))
    rw [hr']
    congr 1
    apply Subtype.ext
    change a*r = min 1 (max 0 (a*r))
    rw [max_eq_right (mul_nonneg ha.le hr.1),
      min_eq_right ((mul_le_mul_of_nonneg_left hr.2 ha.le).trans (by simpa using ha1))]
  have he₂ : (∫ r in (0 : ℝ)..1, f (Paths.suffixTime s t (clampTime r))
      ∂Operators.realLebesgue) =
      ∫ r in (0 : ℝ)..1, F (a+b*r) ∂Operators.realLebesgue := by
    rw [SFLean.Full.W.OPW001.realLebesgue_eq]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have hr' : clampTime r = (⟨r, hr⟩ : Paths.Time) := by
      simpa only using clampTime_eq (⟨r, hr⟩ : Paths.Time)
    change f (Paths.suffixTime s t (clampTime r)) = f (clampTime (a+b*r))
    rw [hr']
    have h0 : 0 ≤ a+b*r := add_nonneg ha.le (mul_nonneg hb.le hr.1)
    have h1 : a+b*r ≤ 1 := by
      calc
        a+b*r ≤ a+b*1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.2 hb.le)
        _ = 1 := by rw [mul_one, hab]
    congr 1
    apply Subtype.ext
    change (s.val + t.val*r)/(s.val+t.val) = min 1 (max 0 (a+b*r))
    rw [max_eq_right h0, min_eq_right h1]
    dsimp [a,b]
    ring
  rw [SFLean.Full.W.OPW001.realLebesgue_eq] at *
  rw [he₁, he₂, intervalIntegral.integral_comp_mul_left F ha.ne',
    intervalIntegral.integral_comp_add_mul F hb.ne']
  simp only [mul_zero, mul_one, add_zero, hab, smul_eq_mul]
  have hs' : s.val * a⁻¹ = s.val + t.val := by
    dsimp [a]
    field_simp [s.property.ne', hsum.ne']
  have ht' : t.val * b⁻¹ = s.val + t.val := by
    dsimp [b]
    field_simp [t.property.ne', hsum.ne']
  rw [← mul_assoc, hs', ← mul_assoc, ht', ← mul_add]
  congr 1
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hi'.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le ha.le]; exact Icc_subset_Icc le_rfl ha1))
    (hi'.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le ha1]; exact Icc_subset_Icc ha.le le_rfl))).symm

end SFLean.Full.W.MGX066
