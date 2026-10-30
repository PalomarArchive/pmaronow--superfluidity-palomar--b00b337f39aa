module

public import SFLean.Full.Contrib.AFC.Drift
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace SFLean.Full.W.AFC11
open SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem drift_power_tendsto_zero (L p : ℝ) (hp : p < 0)
    (hgp : (1 / 12 : ℝ) + p < 0) :
    Tendsto (fun D : ℝ => (L + D ^ (1 / 12 : ℝ)) * D ^ p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun D : ℝ => D ^ p) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hp)
  have h2 : Tendsto (fun D : ℝ => D ^ ((1 / 12 : ℝ) + p)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hgp)
  have h := (h1.const_mul L).add h2
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  rw [Real.rpow_add hD]
  ring

theorem DriftThresholdStatement_holds : SFLean.Full.Contrib.AFC.DriftThresholdStatement := by
  intro s hs t L ht hL
  have hlim1 := (drift_power_tendsto_zero L (-1) (by norm_num) (by norm_num)).const_mul
    (4 * s.alpha0)
  have hlim2 := (drift_power_tendsto_zero L (-(2 / 3)) (by norm_num) (by norm_num)).const_mul
    (32 / t)
  simp only [mul_zero] at hlim1 hlim2
  have hb : 0 < s.b := hs.2.2.2.2.1
  have hev1 := (tendsto_order.1 hlim1).2 t ht
  have hev2 := (tendsto_order.1 hlim2).2 s.b hb
  have hev3 : ∀ᶠ D : ℝ in atTop, 2 ≤ D ^ (1 / 12 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually
      (eventually_ge_atTop 2)
  obtain ⟨D0, hD0⟩ := eventually_atTop.1 (hev1.and (hev2.and hev3))
  refine ⟨max 3 D0, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro q hqt hqa hDq hq
  have hD3 : 3 ≤ density q := (le_max_left _ _).trans hDq
  have hD : 0 < density q := by linarith
  obtain ⟨hsmall1, hsmall2, hlarge⟩ := hD0 (density q) ((le_max_right _ _).trans hDq)
  have ha : 0 < q.alpha := by
    have := hs.1
    have := hqa.1
    linarith
  have hr : 0 < radius q := div_pos ha hD
  have hS : 0 ≤ L + density q ^ (1 / 12 : ℝ) :=
    add_nonneg hL (Real.rpow_nonneg hD.le _)
  have hrbound : radius q ≤ 2 * s.alpha0 / density q :=
    div_le_div_of_nonneg_right hqa.2 hD.le
  have hm : 0 < (halfMesh q : ℝ) := by exact_mod_cast hq.2.1
  have htime : t ≤ radius q ^ 2 * (halfMesh q : ℝ) := by
    have h := (div_le_iff₀ hm).mp hq.2.2.2.1
    simpa only [hqt] using h
  have hmesh : 0 < (meshCount q : ℝ) * radius q := by
    dsimp only [meshCount]
    push_cast
    positivity
  refine ⟨hlarge, ?_, ?_⟩
  · have hsmall : 4 * s.alpha0 * (L + density q ^ (1 / 12 : ℝ)) /
        density q ≤ t := by
      simpa only [Real.rpow_neg_one, div_eq_mul_inv, mul_assoc] using hsmall1.le
    have hslope : 2 * (L + density q ^ (1 / 12 : ℝ)) * radius q ≤ t := by
      calc
        _ ≤ 2 * (L + density q ^ (1 / 12 : ℝ)) *
            (2 * s.alpha0 / density q) :=
          mul_le_mul_of_nonneg_left hrbound (by positivity)
        _ = 4 * s.alpha0 * (L + density q ^ (1 / 12 : ℝ)) / density q := by ring
        _ ≤ t := hsmall
    apply (div_le_iff₀ hmesh).mpr
    simp only [one_mul]
    apply (mul_le_mul_iff_right₀ hr).mp
    norm_num only [meshCount, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [hslope, htime]
  · have hpow : density q ^ (-(2 / 3 : ℝ)) * density q ^ (-(1 / 3 : ℝ)) =
        (density q)⁻¹ := by
      rw [← Real.rpow_add hD]
      norm_num [Real.rpow_neg_one]
    have hsmall := mul_le_mul_of_nonneg_right hsmall2.le
      (Real.rpow_nonneg hD.le (-(1 / 3 : ℝ)))
    change 4 * (L + density q ^ (1 / 12 : ℝ)) *
      ((density q)⁻¹ / delta q) ≤ (s.b * density q ^ (-(1 / 3 : ℝ))) / 16
    rw [delta, hqt]
    calc
      _ = ((32 / t) * ((L + density q ^ (1 / 12 : ℝ)) *
          density q ^ (-(2 / 3 : ℝ))) * density q ^ (-(1 / 3 : ℝ))) / 16 := by
        rw [mul_assoc (32 / t), mul_assoc (L + density q ^ (1 / 12 : ℝ)), hpow]
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hsmall (by norm_num)

end SFLean.Full.W.AFC11
