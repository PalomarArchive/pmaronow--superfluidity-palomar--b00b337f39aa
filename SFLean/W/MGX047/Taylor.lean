module

public import SFLean.W.MGX047.Measurability
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047

def phaseRemainder (x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (x : ℂ)) - (1 - Complex.I * (x : ℂ) - (x : ℂ)^2/2)

theorem phaseRemainder_zero : phaseRemainder 0 = 0 := by simp [phaseRemainder]

theorem norm_phaseRemainder_le (x : ℝ) : ‖phaseRemainder x‖ ≤ 4*x^2 := by
  have hz : ‖-Complex.I * (x : ℂ)‖ = |x| := by simp [norm_mul]
  by_cases hx : |x| ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le (x := -Complex.I * (x : ℂ)) (hz.trans_le hx)
    have heq : phaseRemainder x =
        (Complex.exp (-Complex.I * (x : ℂ)) - 1 - (-Complex.I * (x : ℂ))) + (x : ℂ)^2/2 := by
      unfold phaseRemainder
      ring
    rw [heq]
    calc
      _ ≤ ‖Complex.exp (-Complex.I * (x : ℂ)) - 1 - (-Complex.I * (x : ℂ))‖ +
          ‖(x : ℂ)^2/2‖ := norm_add_le _ _
      _ ≤ |x|^2 + x^2/2 := by
        simpa [hz, norm_div, norm_pow, sq_abs] using
          add_le_add h (le_refl ‖(x : ℂ)^2/2‖)
      _ ≤ _ := by rw [sq_abs]; nlinarith [sq_nonneg x]
  · have he : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have hb : ‖(1 : ℂ) - Complex.I * (x : ℂ) - (x : ℂ)^2/2‖ ≤
        1 + |x| + x^2/2 := by
      calc
        _ ≤ ‖(1 : ℂ) - Complex.I * (x : ℂ)‖ + ‖(x : ℂ)^2/2‖ := norm_sub_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖Complex.I * (x : ℂ)‖) + ‖(x : ℂ)^2/2‖ := by
          gcongr
          exact norm_sub_le _ _
        _ = _ := by simp [norm_mul, norm_pow, norm_div, sq_abs]
    have hx1 : 1 < |x| := lt_of_not_ge hx
    calc
      _ ≤ ‖Complex.exp (-Complex.I * (x : ℂ))‖ +
          ‖(1 : ℂ) - Complex.I * (x : ℂ) - (x : ℂ)^2/2‖ := norm_sub_le _ _
      _ ≤ 1 + (1 + |x| + x^2/2) := by rw [he]; exact add_le_add le_rfl hb
      _ ≤ _ := by nlinarith [sq_abs x, sq_nonneg (|x|-1)]

theorem phaseRemainder_isLittleO :
    phaseRemainder =o[𝓝 0] (fun x : ℝ => (x : ℂ)^2) := by
  have hz : Tendsto (fun x : ℝ => -Complex.I * (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.const_mul (-Complex.I)).tendsto 0)
  have h := (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hz
  have heq : (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ)) -
      ∑ i ∈ Finset.range (2+1), (-Complex.I * (x : ℂ))^i/(i.factorial : ℂ)) =
      phaseRemainder := by
    funext x
    norm_num [phaseRemainder, Finset.sum_range_succ]
    ring_nf
    simp [Complex.I_sq]
    ring
  dsimp only [Function.comp_def] at h
  rw [heq] at h
  convert h.neg_right using 1
  funext x
  simp [mul_pow, Complex.I_sq]

def scaledPhase (a b t : ℝ) : ℝ := 2*t*a + Real.sqrt (2*t)*b

theorem scaledPhase_sq_le (a b : ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (scaledPhase a b t)^2 ≤ (8*a^2 + 4*b^2)*t := by
  have hs := Real.sq_sqrt (show 0 ≤ 2*t by positivity)
  have ht2 : t^2 ≤ t := by nlinarith
  have hab := sq_nonneg (2*t*a-Real.sqrt (2*t)*b)
  have htA := mul_le_mul_of_nonneg_right ht2 (sq_nonneg a)
  have hsB := congrArg (fun q : ℝ => q*b^2) hs
  unfold scaledPhase
  nlinarith

theorem tendsto_scaledPhase_remainder (a b : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ • phaseRemainder (scaledPhase a b t))
      (𝓝[>] 0) (𝓝 0) := by
  have hφ : Tendsto (scaledPhase a b) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (scaledPhase a b) := by unfold scaledPhase; fun_prop
    simpa only [scaledPhase, mul_zero, zero_mul, Real.sqrt_zero, add_zero] using
      (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hb : (fun t : ℝ => (scaledPhase a b t : ℂ)^2) =O[𝓝[>] 0]
      (fun t : ℝ => (t : ℂ)) := by
    refine IsBigO.of_bound (8*a^2 + 4*b^2) ?_
    have hu : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hu] with t ht ht1
    change 0 < t at ht
    change t < 1 at ht1
    simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      abs_of_pos ht] using scaledPhase_sq_le a b ht ht1.le
  have h := ((phaseRemainder_isLittleO.comp_tendsto hφ).trans_isBigO hb).tendsto_div_nhds_zero
  simpa only [Function.comp_def, div_eq_mul_inv, Complex.real_smul, Complex.ofReal_inv, mul_comm] using h

theorem norm_scaledPhase_remainder_le (a b : ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖t⁻¹ • phaseRemainder (scaledPhase a b t)‖ ≤ 4*(8*a^2 + 4*b^2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  apply (mul_le_mul_of_nonneg_left (norm_phaseRemainder_le _) (inv_nonneg.mpr ht.le)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (scaledPhase_sq_le a b ht ht1) (by norm_num : (0 : ℝ) ≤ 4))
    (inv_nonneg.mpr ht.le)).trans_eq
  field_simp

end SFLean.Full.W.MGX047
