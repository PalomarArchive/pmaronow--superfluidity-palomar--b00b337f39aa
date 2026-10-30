module

public import SFLean.W.AFC.Gaussian
public import SFLean.Full.Contrib.AFC.Tests
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC
open SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem DiameterPaymentStatement_holds : DiameterPaymentStatement := by
  intro hg t a ht ha
  obtain ⟨C, c, hC, hc, h⟩ := hg
  have hb : 0 < c/(2*t) := by positivity
  have hl : Tendsto (fun D : ℝ => D^a*Real.exp (-(c/(2*t))*D^(1/6 : ℝ)))
      atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (6*a) (c/(2*t)) hb).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6))
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with D hD
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul hD]
    congr 2
    ring
  obtain ⟨D0, hD0⟩ := eventually_atTop.1 ((tendsto_order.1 hl).2 1 (by norm_num))
  refine ⟨C, max 3 D0, hC, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro q hqt hDen
  have hD3 : 3 ≤ density q := (le_max_left _ _).trans hDen
  have hD : 0 < density q := by linarith
  have hp : 0 < density q^(1/12 : ℝ) := Real.rpow_pos_of_pos hD _
  have hsq : (density q^(1/12 : ℝ))^2 = density q^(1/6 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
    norm_num
  have hpaya : Real.exp (-(c/(2*t))*density q^(1/6 : ℝ)) ≤ density q^(-a) := by
    rw [Real.rpow_neg hD.le, ← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hD a)).mpr
    nlinarith [hD0 (density q) ((le_max_right _ _).trans hDen)]
  have hdelta : delta q = 2*t := by simp only [delta, hqt]
  calc
    _ ≤ ENNReal.ofReal (C*Real.exp (-c*(density q^(1/12 : ℝ))^2/delta q)) :=
      h (delta q) (density q^(1/12 : ℝ)) 0 (by rw [hdelta]; positivity) hp
    _ ≤ ENNReal.ofReal (C*density q^(-a)) := by
      rw [hdelta, hsq, show -c*density q^(1/6 : ℝ)/(2*t) =
        -(c/(2*t))*density q^(1/6 : ℝ) by ring]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpaya hC.le)

end SFLean.Full.W.AFC
