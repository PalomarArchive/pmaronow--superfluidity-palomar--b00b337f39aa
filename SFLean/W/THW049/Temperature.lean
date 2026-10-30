module

public import SFLean.W.THW049.Bounds

@[expose] public section

noncomputable section

open Filter
open scoped Topology
open SFLean.Full.Thermal.Energy

namespace SFLean.Full.W.THW049

theorem TemperatureThresholdStatement_holds (alpha0 C Cf Ccut b : ℝ) :
    SFLean.Full.Thermal.Energy.TemperatureThresholdStatement alpha0 C Cf Ccut b := by
  intro ha0 hC hf hcut hb hb1
  have ha0pos : 0 < alpha0 := by linarith
  have hc := cubeConstant_pos
  have hlogratio : Tendsto (fun D : ℝ => Real.log D / D) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have htemp := log_window_tendsto alpha0
  have htempC : Tendsto (fun D : ℝ => (C+1)*((alpha0/16)/Real.log D)) atTop (𝓝 0) := by
    simpa only [mul_zero] using htemp.const_mul (C+1)
  have hrad : Tendsto (fun D : ℝ => (2*alpha0)*Real.rpow D (-2/3 : ℝ))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_eq_pow, neg_div, mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2/3)).const_mul (2*alpha0)
  have hscale : Tendsto (fun D : ℝ => b*Real.rpow D (-1/3 : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_eq_pow, neg_div, mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).const_mul b
  have hsmall : Tendsto (fun D : ℝ => Ccut*(2*alpha0)^3/D^2) atTop (𝓝 0) := by
    convert (tendsto_inv_atTop_zero.pow 2).const_mul (Ccut*(2*alpha0)^3) using 1 <;>
      simp [div_eq_mul_inv, inv_pow]
  have hbudgets : ∀ᶠ D : ℝ in atTop,
      1 < D ∧ 2*Cf ≤ D ∧ D⁻¹ ≤ 1/4 ∧
      Real.log D / D ≤ alpha0/16 ∧ (alpha0/16)/Real.log D ≤ 1/4 ∧
      (C+1)*((alpha0/16)/Real.log D) ≤ cubeConstant/128 ∧
      C/D ≤ cubeConstant/128 ∧ Real.rpow (2*alpha0) (5/2 : ℝ)/D ≤ 1/16 ∧
      (2*alpha0)*Real.rpow D (-2/3 : ℝ) < b ∧
      b*Real.rpow D (-1/3 : ℝ) < 1/2 ∧ Ccut*(2*alpha0)^3/D^2 ≤ 1/4 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (2*Cf),
      tendsto_inv_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1/4),
      hlogratio.eventually_le_const (by positivity : 0 < alpha0/16),
      htemp.eventually_le_const (by norm_num : (0 : ℝ) < 1/4),
      htempC.eventually_le_const (by positivity : 0 < cubeConstant/128),
      (const_div_density_tendsto C).eventually_le_const (by positivity : 0 < cubeConstant/128),
      (const_div_density_tendsto (Real.rpow (2*alpha0) (5/2 : ℝ))).eventually_le_const
        (by norm_num : (0 : ℝ) < 1/16),
      hrad.eventually_lt_const hb, hscale.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
      hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1/4)]
      with D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨Dbase, hbase⟩ := eventually_atTop.1 hbudgets
  refine ⟨max Dbase 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro p w hp ha hD hwin
  obtain ⟨hd1, hCf, hinv, hlog, htemp4, htempC, hCD, hpower, hrad, hscale, hsmall⟩ :=
    hbase (density p) ((le_max_left Dbase 2).trans hD)
  have halpha : 1 ≤ p.alpha := by linarith [ha.1]
  have hT : p.T ≤ (alpha0/16)/Real.log (density p) := by
    cases w with
    | inverseDensity =>
      apply le_trans hwin
      apply (le_div_iff₀ (Real.log_pos hd1)).2
      simpa only [div_eq_mul_inv, mul_comm] using hlog
    | logarithmic => exact hwin.2
  have hT4 : p.T ≤ 1/4 := hT.trans htemp4
  have hT1 : p.T ≤ 1 := by linarith
  refine ⟨hT4, ⟨hp, halpha, hd1.le, hT1, hb, hb1,
    radius_lt_scale p alpha0 b hp ha.2 hrad, hscale⟩, ?_,
    increment_budget p alpha0 Cf hp ha hf hd1 hCf hT, ?_⟩
  · exact rawLower_budget p C hp hC.le hT1
      (coefficient_budget p alpha0 hp ha halpha hinv hpower)
      ((mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ C+1)).trans htempC) hCD
  · apply le_trans ?_ hsmall
    apply div_le_div_of_nonneg_right _ (sq_nonneg (density p))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.2.2.1.le ha.2 3) hcut.le

end SFLean.Full.W.THW049
