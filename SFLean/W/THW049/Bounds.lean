module

public import SFLean.Full.Thermal.Energy.Temperature
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Filter
open scoped Topology
open SFLean.Full.Thermal.Energy

namespace SFLean.Full.W.THW049

theorem cubeConstant_pos : 0 < cubeConstant := by
  unfold cubeConstant
  positivity

theorem const_div_density_tendsto (a : ℝ) :
    Tendsto (fun D : ℝ => a / D) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul a

theorem log_window_tendsto (alpha0 : ℝ) :
    Tendsto (fun D : ℝ => (alpha0 / 16) / Real.log D) atTop (𝓝 0) :=
  Real.tendsto_log_atTop.const_div_atTop (alpha0 / 16)

theorem rawLower_budget (p : Parameters) (C : ℝ) (hp : parametersValid p)
    (hC : 0 ≤ C) (hT : p.T ≤ 1)
    (hkin : lowerConstant p.geometry * p.alpha + cubeConstant / 64 ≤
      globalCoefficient p / 2)
    (hsmallT : (C + 1) * p.T ≤ cubeConstant / 128)
    (hsmallD : C / density p ≤ cubeConstant / 128) :
    lowerConstant p.geometry * p.alpha * (p.N : ℝ) ≤ rawLower p C := by
  have hV := hp.1.2
  have hN : (0 : ℝ) < p.N := by exact_mod_cast hp.2.1
  have hN1 : (1 : ℝ) ≤ p.N := by exact_mod_cast hp.2.1
  have hT0 := hp.2.2.2.1
  have hpow : Real.rpow p.T (3/2 : ℝ) ≤ 1 :=
    Real.rpow_le_one hT0.le hT (by norm_num)
  have hprod : p.T * Real.rpow p.T (3/2 : ℝ) ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hT hpow (Real.rpow_nonneg hT0.le _) zero_le_one
      _ = 1 := by ring
  have hzero : size p.geometry * zeroMode p.geometry ≤ 1 := by
    cases hg : p.geometry with
    | torus L =>
      have hv : L.val ^ 3 ≠ 0 := by simpa only [hg, size] using hV.ne'
      simp [size, zeroMode, hv]
    | container U => simp [size, zeroMode]
  have hz := mul_le_mul_of_nonneg_left (hzero.trans hN1) (mul_nonneg hC hT0.le)
  have ht := mul_le_mul_of_nonneg_left hprod (mul_nonneg hC hV.le)
  have hidentity : C / density p * (p.N : ℝ) = C * size p.geometry := by
    dsimp only [density]
    field_simp
  have he := mul_le_mul_of_nonneg_right (add_le_add hsmallT hsmallD) hN.le
  have hk := mul_le_mul_of_nonneg_right hkin hN.le
  dsimp only [rawLower]
  rw [add_mul, hidentity] at he
  nlinarith

theorem coefficient_budget (p : Parameters) (alpha0 : ℝ) (hp : parametersValid p)
    (ha : alphaWindow p alpha0) (ha1 : 1 ≤ p.alpha)
    (hinv : (density p)⁻¹ ≤ 1/4)
    (hpower : Real.rpow (2*alpha0) (5/2 : ℝ) / density p ≤ 1/16) :
    lowerConstant p.geometry * p.alpha + cubeConstant / 64 ≤
      globalCoefficient p / 2 := by
  have hc := cubeConstant_pos
  have hca : cubeConstant ≤ cubeConstant * p.alpha := by nlinarith
  cases hg : p.geometry with
  | torus L =>
    have h := mul_le_mul_of_nonneg_left hinv (mul_nonneg hc.le hp.2.2.1.le)
    simp only [globalCoefficient, lowerConstant, hg, div_eq_mul_inv] at *
    nlinarith
  | container U =>
    have hpow := Real.rpow_le_rpow hp.2.2.1.le ha.2 (by norm_num : (0 : ℝ) ≤ 5/2)
    have hd := (div_le_div_of_nonneg_right hpow hp.2.2.2.2.le).trans hpower
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ cubeConstant/4 by positivity)
    simp only [globalCoefficient, lowerConstant, hg, div_eq_mul_inv] at *
    linear_combination h + hca / 32

theorem increment_budget (p : Parameters) (alpha0 Cf : ℝ) (hp : parametersValid p)
    (ha : alphaWindow p alpha0) (hf : 0 < Cf) (hD : 1 < density p)
    (hCf : 2*Cf ≤ density p) (hT : p.T ≤ (alpha0/16) / Real.log (density p)) :
    IncrementTemperatureCondition p Cf := by
  intro j hj hjN
  have hV := hp.1.2
  have hd := hp.2.2.2.2
  have hlog := Real.log_pos hD
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hjle : (j : ℝ) ≤ 2 * (p.N : ℝ) := by exact_mod_cast hjN
  have harg : Cf*(j : ℝ)/size p.geometry ≤ (density p)^2 := by
    calc
      _ ≤ Cf*(2*(p.N : ℝ))/size p.geometry := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hjle hf.le) hV.le
      _ = (2*Cf)*density p := by unfold density; ring
      _ ≤ density p * density p := mul_le_mul_of_nonneg_right hCf hd.le
      _ = (density p)^2 := by ring
  have hl : Real.log (Cf*(j : ℝ)/size p.geometry) ≤ 2*Real.log (density p) := by
    calc
      _ ≤ Real.log ((density p)^2) := Real.log_le_log (by positivity) harg
      _ = _ := by rw [Real.log_pow]; norm_num
  have hm : max (Real.log (Cf*(j : ℝ)/size p.geometry)) 0 ≤
      2*Real.log (density p) := max_le hl (by positivity)
  have hpay := (le_div_iff₀ hlog).1 hT
  calc
    _ ≤ p.T * (2*Real.log (density p)) := mul_le_mul_of_nonneg_left hm hp.2.2.2.1.le
    _ ≤ p.alpha/4 := by linarith [ha.1]

theorem radius_lt_scale (p : Parameters) (alpha0 b : ℝ) (hp : parametersValid p)
    (ha : p.alpha ≤ 2*alpha0)
    (hr : (2*alpha0)*Real.rpow (density p) (-2/3 : ℝ) < b) :
    radius p < b*Real.rpow (density p) (-1/3 : ℝ) := by
  have hd := hp.2.2.2.2
  have hpow : 0 < Real.rpow (density p) (-1/3 : ℝ) := Real.rpow_pos_of_pos hd _
  calc
    radius p ≤ (2*alpha0)/(density p) := div_le_div_of_nonneg_right ha hd.le
    _ = ((2*alpha0)*Real.rpow (density p) (-2/3 : ℝ)) *
        Real.rpow (density p) (-1/3 : ℝ) := by
      simp only [Real.rpow_eq_pow]
      rw [mul_assoc, ← Real.rpow_add hd]
      norm_num [Real.rpow_neg_one, div_eq_mul_inv]
    _ < b*Real.rpow (density p) (-1/3 : ℝ) := mul_lt_mul_of_pos_right hr hpow

end SFLean.Full.W.THW049
