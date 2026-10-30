module

public import SFLean.W.LNX028.Bridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.LNX028

open SFLean.Full.NCRI

theorem three_halves (a : ℝ) (ha : 0 < a) :
    a^(3/2 : ℝ) = a*Real.sqrt a := by
  rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add ha, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

theorem interval_factor_bound (d a : ℝ) (hd : 1 ≤ d) (ha : 0 < a) (ha1 : a ≤ 1) :
    (1+d^(1/12 : ℝ))^3*(1+1/(a*Real.sqrt a)) ≤
      16*d^(1/4 : ℝ)/a^(3/2 : ℝ) := by
  have hd0 : 0 ≤ d := by linarith
  have hR : 1 ≤ d^(1/12 : ℝ) := Real.one_le_rpow hd (by norm_num)
  have he : (d^(1/12 : ℝ))^3 = d^(1/4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]
    norm_num
  have hcub : (1+d^(1/12 : ℝ))^3 ≤ 8*d^(1/4 : ℝ) := by
    calc
      _ ≤ (2*d^(1/12 : ℝ))^3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 8*(d^(1/12 : ℝ))^3 := by ring
      _ = _ := by rw [he]
  have hden : 0 < a*Real.sqrt a := mul_pos ha (Real.sqrt_pos.2 ha)
  have hden1 : a*Real.sqrt a ≤ 1 := by
    have hsqrt : Real.sqrt a ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha1
    calc
      _ ≤ (1 : ℝ)*1 := mul_le_mul ha1 hsqrt (Real.sqrt_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hsing : 1+1/(a*Real.sqrt a) ≤ 2/(a*Real.sqrt a) := by
    apply (le_div_iff₀ hden).2
    field_simp
    linarith
  calc
    _ ≤ (8*d^(1/4 : ℝ))*(2/(a*Real.sqrt a)) :=
      mul_le_mul hcub hsing (by positivity) (by positivity)
    _ = _ := by rw [three_halves a ha]; ring

theorem heatDensity_le (β : Duration) (x : R3) :
    SFLean.Full.Defs.Paths.heatDensity β x ≤ (4*Real.pi*β.val)^(-(3/2) : ℝ) := by
  unfold SFLean.Full.Defs.Paths.heatDensity
  simp only [neg_div]
  have ht := β.property
  have hH : 0 ≤ (4*Real.pi*β.val)^(-(3/2) : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  apply mul_le_of_le_one_right hH
  apply Real.exp_le_one_iff.2
  exact neg_nonpos.2 (div_nonneg (sq_nonneg _) (by positivity))

def intervalConstant (t : Duration) : ℝ :=
  16*OAI.HardSphere.Bridge.hitConstant*
    (4*Real.pi*(2*t.val))^(-(3/2) : ℝ)*t.val^(3/2 : ℝ)

theorem intervalConstant_pos (t : Duration) : 0 < intervalConstant t := by
  have ht := t.property
  have hc := OAI.HardSphere.Bridge.hitConstant_pos
  unfold intervalConstant
  positivity

theorem normalize_interval_constant (t : Duration) (r d a : ℝ) (ha : 0 < a) :
    (4*Real.pi*(2*t.val))^(-(3/2) : ℝ)*
      (OAI.HardSphere.Bridge.hitConstant*r^3*(16*d^(1/4 : ℝ)/a^(3/2 : ℝ))) =
      intervalConstant t*r^3*d^(1/4 : ℝ)/(t.val^(3/2 : ℝ)*a^(3/2 : ℝ)) := by
  have ht := Real.rpow_pos_of_pos t.property (3/2 : ℝ)
  unfold intervalConstant
  field_simp

end SFLean.Full.W.LNX028
