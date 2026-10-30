module

public import SFLean.Statements.Skeleton.Nodes
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
open Real
namespace SFLean.Skeleton

/-- The lower mass of Lemma 9.8 is positive for positive time. -/
theorem zminus_pos {t : ℝ} (ht : 0 < t) : 0 < zminus t := by
  unfold zminus gstar
  have : 0 < (4 * π * t) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- Squaring the negative three-halves power gives the reciprocal cube. -/
theorem mass_rpow_neg_three_halves_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(3 / 2 : ℝ))) ^ 2 = (x ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

/-- Lemma 9.8 (`lem:slab-mass`): the explicit masses satisfy NodeMassBoundsStatement. -/
theorem node_mass_bounds : NodeMassBoundsStatement := by
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  refine ⟨zminus_pos ht0, ?_⟩
  have hz0 : 0 ≤ zminus t := (zminus_pos ht0).le
  have hp0 : 0 ≤ zplus t := Real.rpow_nonneg (by positivity) _
  refine le_of_pow_le_pow_left₀ two_ne_zero hp0 ?_
  have ha : 0 < 4 * π * t := by positivity
  have hb : 0 < 8 * π * t := by positivity
  have hplus : zplus t ^ 2 = ((8 * π * t) ^ 3)⁻¹ := mass_rpow_neg_three_halves_sq hb
  have hg : gstar t ^ 2 = ((4 * π * t) ^ 3)⁻¹ * Real.exp (-(100 / t)) ^ 2 := by
    unfold gstar; rw [mul_pow, mass_rpow_neg_three_halves_sq ha]
  have hminus : zminus t ^ 2 =
      (0.98 * 0.9 ^ 2) ^ 2 * ((4 * π * t) ^ 3)⁻¹ ^ 2 * Real.exp (-(100 / t)) ^ 4 := by
    unfold zminus; rw [hg]; ring
  rw [hplus, hminus]
  -- `e^{-400/t} ≤ 6 t^3 / 400^3`
  have hu : 0 ≤ 400 / t := by positivity
  have hexp : (400 / t) ^ 3 / 6 ≤ Real.exp (400 / t) := by
    have := Real.pow_div_factorial_le_exp (x := 400 / t) hu 3
    simpa [Nat.factorial] using this
  have hE : Real.exp (-(100 / t)) ^ 4 = (Real.exp (400 / t))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  rw [hE]
  have hEpos : 0 < Real.exp (400 / t) := Real.exp_pos _
  have hpi : π ≤ 4 := Real.pi_le_four
  have hpi3 : 3 < π := Real.pi_gt_three
  set a := 4 * π * t with ha_def
  set b := 8 * π * t with hb_def
  set E := Real.exp (400 / t) with hE_def
  set c : ℝ := 0.98 * 0.9 ^ 2 with hc_def
  have hc0 : 0 ≤ c := by rw [hc_def]; norm_num
  have hc1 : c ^ 2 ≤ 1 := by rw [hc_def]; norm_num
  have hrw : c ^ 2 * ((a ^ 3)⁻¹) ^ 2 * E⁻¹ = c ^ 2 / ((a ^ 3) ^ 2 * E) := by
    field_simp
  rw [hrw, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hb32 : b ≤ 32 * t := by rw [hb_def]; nlinarith
  have ha12 : 12 * t ≤ a := by rw [ha_def]; nlinarith
  have ht3 : 0 < t ^ 3 := by positivity
  have ht31 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1
  have hEt : 400 ^ 3 / 6 ≤ E * t ^ 3 := by
    have h1 : (400 / t) ^ 3 = 400 ^ 3 / t ^ 3 := by rw [div_pow]
    rw [h1] at hexp
    have h2 := mul_le_mul_of_nonneg_right hexp ht3.le
    have h3 : 400 ^ 3 / t ^ 3 / 6 * t ^ 3 = 400 ^ 3 / 6 := by field_simp
    linarith
  calc c ^ 2 * b ^ 3 ≤ 1 * (32 * t) ^ 3 := by gcongr
    _ = 32768 * t ^ 3 := by ring
    _ ≤ (12 ^ 6 * t ^ 3) * (400 ^ 3 / 6) := by nlinarith
    _ ≤ (12 ^ 6 * t ^ 3) * (E * t ^ 3) := by gcongr
    _ = (12 * t) ^ 6 * E := by ring
    _ ≤ (a ^ 3) ^ 2 * E := by
        rw [← pow_mul]; gcongr


end SFLean.Skeleton
