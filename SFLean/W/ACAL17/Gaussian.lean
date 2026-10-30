module

public import SFLean.W.NIX018.PoissonHeat
public import Mathlib.Analysis.SumIntegralComparisons

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL17

theorem gaussian_antitone (c : ℝ) (hc : 0 ≤ c) :
    AntitoneOn (fun x : ℝ => Real.exp (-c * x ^ 2)) (Ici 0) := by
  intro x hx y _ hxy
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (neg_nonpos.mpr hc)

theorem integer_gaussian_bound (c : ℝ) (hc : 0 < c) :
    (∑' z : ℤ, Real.exp (-c * (z : ℝ) ^ 2)) ≤ 1 + Real.sqrt (Real.pi / c) := by
  have hs := NIX018.summable_int_gaussian hc
  have hi := (gaussian_antitone c hc.le).tsum_add_one_le_integral
    (integrable_exp_neg_mul_sq hc).integrableOn (fun _ _ => Real.exp_nonneg _)
  rw [integral_gaussian_Ioi] at hi
  have hn : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) :=
    hs.comp_injective (fun m n h => by exact_mod_cast h)
  have hj : Function.Injective (fun n : ℕ => -(n + 1 : ℤ)) := by
    intro m n h
    change -(m + 1 : ℤ) = -(n + 1 : ℤ) at h
    omega
  have he := tsum_of_nat_of_neg_add_one (f := fun z : ℤ => Real.exp (-c * (z : ℝ)^2))
    (by simpa using hn) (hs.comp_injective hj)
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one,
    neg_sq] at he
  rw [hn.tsum_eq_zero_add] at he
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, Real.exp_zero] at he
  simp only [Nat.cast_add, Nat.cast_one] at hi
  linarith

theorem integer_gaussian_bound_ennreal (c : ℝ) (hc : 0 < c) :
    (∑' z : ℤ, ENNReal.ofReal (Real.exp (-c * (z : ℝ) ^ 2))) ≤
      ENNReal.ofReal (1 + Real.sqrt (Real.pi / c)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _)
    (NIX018.summable_int_gaussian hc)]
  exact ENNReal.ofReal_le_ofReal (integer_gaussian_bound c hc)

theorem cube_add_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  nlinarith [mul_nonneg (sq_nonneg (x - y)) (add_nonneg hx hy)]

theorem rpow_neg_three_halves (s : ℝ) (hs : 0 < s) :
    Real.rpow s (-3 / 2 : ℝ) = ((Real.sqrt s) ^ 3)⁻¹ := by
  rw [Real.rpow_eq_pow, show (-3 / 2 : ℝ) = -((1 / 2) * 3) by norm_num,
    Real.rpow_neg hs.le, Real.rpow_mul hs.le, Real.rpow_ofNat,
    ← Real.sqrt_eq_rpow]

theorem sqrt_gaussian_scale_bound (L : SFLean.Full.Operators.Length) (s : ℝ)
    (hs : 0 < s) :
    Real.sqrt (Real.pi / (s * (2 * Real.pi / L.val) ^ 2)) ≤ L.val / Real.sqrt s := by
  have hL := L.property
  have hc : 0 < s * (2 * Real.pi / L.val) ^ 2 := by
    exact mul_pos hs (sq_pos_of_pos (by positivity))
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, (div_le_iff₀ hc).mpr ?_⟩
  have he : (L.val / Real.sqrt s) ^ 2 * (s * (2 * Real.pi / L.val) ^ 2) =
      4 * Real.pi ^ 2 := by
    rw [div_pow, Real.sq_sqrt hs.le]
    field_simp [ne_of_gt hL]
    ring
  rw [he]
  nlinarith [Real.two_le_pi]

theorem freeHeat_bound (L : SFLean.Full.Operators.Length) (s : ℝ) (hs : 0 < s) :
    SFLean.Full.Normal.freeHeat L s ≤
      ENNReal.ofReal (4 * (1 + L.val ^ 3 * Real.rpow s (-3 / 2 : ℝ))) := by
  have hL := L.property
  have hc : 0 < s * (2 * Real.pi / L.val) ^ 2 := by
    exact mul_pos hs (sq_pos_of_pos (by positivity))
  have hb := (integer_gaussian_bound_ennreal _ hc).trans
    (ENNReal.ofReal_le_ofReal (add_le_add_right (sqrt_gaussian_scale_bound L s hs) 1))
  rw [NIX018.freeHeat_factor]
  calc
    _ ≤ ENNReal.ofReal (1 + L.val / Real.sqrt s) ^ 3 := pow_le_pow_left' hb 3
    _ = ENNReal.ofReal ((1 + L.val / Real.sqrt s) ^ 3) :=
      (ENNReal.ofReal_pow (by positivity) _).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have he : (L.val / Real.sqrt s) ^ 3 =
          L.val ^ 3 * Real.rpow s (-3 / 2 : ℝ) := by
        rw [rpow_neg_three_halves s hs, div_pow, div_eq_mul_inv]
      have h := cube_add_bound 1 (L.val / Real.sqrt s) zero_le_one (by positivity)
      simpa only [one_pow, he] using h

end SFLean.Full.W.ACAL17
