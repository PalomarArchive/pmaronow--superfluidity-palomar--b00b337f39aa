module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Port of L4 probe P2, manuscript edaf382. -/

open Real Finset

namespace SFLean.Normal.Zeta

theorem rpow_neg_five_halves_eq (k : ℝ) (hk : 0 < k) :
    k ^ (-(5 / 2 : ℝ)) = 1 / (k ^ 2 * Real.sqrt k) := by
  rw [Real.rpow_neg hk.le, Real.sqrt_eq_rpow, one_div]
  congr 1
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_two]

theorem rpow_neg_five_halves_le (k : ℝ) (hk : 0 < k) (s : ℝ) (hs0 : 0 < s) (hs : s ^ 2 ≤ k) :
    k ^ (-(5 / 2 : ℝ)) ≤ 1 / (k ^ 2 * s) := by
  rw [rpow_neg_five_halves_eq k hk]
  have h2 : s ≤ Real.sqrt k := Real.le_sqrt_of_sq_le hs
  gcongr

/-- Integral tail: `∑_{i<n} (M+i+1)^{-5/2} ≤ (2/3) M^{-3/2}`. -/
theorem tail_le (M : ℕ) (hM : 0 < M) (n : ℕ) :
    ∑ i ∈ range n, ((M : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤
      (2 / 3) * (M : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(5 / 2 : ℝ))) (Set.Icc (M : ℝ) (M + n)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hM' hx.1) hxy (by norm_num)
  have h := hanti.sum_le_integral
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hint : ∫ x in (M : ℝ)..(M + n), x ^ (-(5 / 2 : ℝ)) ∂realLebesgue =
      (((M : ℝ) + n) ^ (-(5 / 2 : ℝ) + 1) - (M : ℝ) ^ (-(5 / 2 : ℝ) + 1)) / (-(5 / 2 : ℝ) + 1) := by
    apply integral_rpow
    right
    refine ⟨by norm_num, ?_⟩
    intro h0
    rcases Set.mem_uIcc.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  change _ ≤ (∫ x in (M : ℝ)..(M + n), x ^ (-(5 / 2 : ℝ)) ∂realLebesgue) at h
  rw [hint] at h
  have he : (-(5 / 2 : ℝ) + 1) = -(3 / 2) := by norm_num
  rw [he] at h
  have hpos : 0 ≤ ((M : ℝ) + n) ^ (-(3 / 2 : ℝ)) := by positivity
  have hrw : (((M : ℝ) + n) ^ (-(3 / 2 : ℝ)) - (M : ℝ) ^ (-(3 / 2 : ℝ))) / (-(3 / 2 : ℝ)) =
      (2 / 3) * ((M : ℝ) ^ (-(3 / 2 : ℝ)) - ((M : ℝ) + n) ^ (-(3 / 2 : ℝ))) := by ring
  rw [hrw] at h
  linarith

theorem twenty_rpow : (20 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / (20 * 4.4721) := by
  have hk : (0 : ℝ) < 20 := by norm_num
  have h1 : (20 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (20 * Real.sqrt 20) := by
    rw [Real.rpow_neg hk.le, Real.sqrt_eq_rpow, one_div]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one]
  rw [h1]
  have h2 : (4.4721 : ℝ) ≤ Real.sqrt 20 := Real.le_sqrt_of_sq_le (by norm_num)
  gcongr

theorem summable_shift : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
  have h := (Real.summable_nat_rpow (p := -(5 / 2 : ℝ))).mpr (by norm_num)
  have h' := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using h'

theorem partial20 : ∑ m ∈ range 20, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) ≤ 1.33432 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  have t1 : ((0 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) ≤ 1 := by norm_num
  have t2 := rpow_neg_five_halves_le (1 + 1) (by norm_num) 1.4142 (by norm_num) (by norm_num)
  have t3 := rpow_neg_five_halves_le (2 + 1) (by norm_num) 1.732 (by norm_num) (by norm_num)
  have t4 := rpow_neg_five_halves_le (3 + 1) (by norm_num) 2 (by norm_num) (by norm_num)
  have t5 := rpow_neg_five_halves_le (4 + 1) (by norm_num) 2.236 (by norm_num) (by norm_num)
  have t6 := rpow_neg_five_halves_le (5 + 1) (by norm_num) 2.4494 (by norm_num) (by norm_num)
  have t7 := rpow_neg_five_halves_le (6 + 1) (by norm_num) 2.6457 (by norm_num) (by norm_num)
  have t8 := rpow_neg_five_halves_le (7 + 1) (by norm_num) 2.8284 (by norm_num) (by norm_num)
  have t9 := rpow_neg_five_halves_le (8 + 1) (by norm_num) 3 (by norm_num) (by norm_num)
  have t10 := rpow_neg_five_halves_le (9 + 1) (by norm_num) 3.1622 (by norm_num) (by norm_num)
  have t11 := rpow_neg_five_halves_le (10 + 1) (by norm_num) 3.3166 (by norm_num) (by norm_num)
  have t12 := rpow_neg_five_halves_le (11 + 1) (by norm_num) 3.4641 (by norm_num) (by norm_num)
  have t13 := rpow_neg_five_halves_le (12 + 1) (by norm_num) 3.6055 (by norm_num) (by norm_num)
  have t14 := rpow_neg_five_halves_le (13 + 1) (by norm_num) 3.7416 (by norm_num) (by norm_num)
  have t15 := rpow_neg_five_halves_le (14 + 1) (by norm_num) 3.8729 (by norm_num) (by norm_num)
  have t16 := rpow_neg_five_halves_le (15 + 1) (by norm_num) 4 (by norm_num) (by norm_num)
  have t17 := rpow_neg_five_halves_le (16 + 1) (by norm_num) 4.1231 (by norm_num) (by norm_num)
  have t18 := rpow_neg_five_halves_le (17 + 1) (by norm_num) 4.2426 (by norm_num) (by norm_num)
  have t19 := rpow_neg_five_halves_le (18 + 1) (by norm_num) 4.3588 (by norm_num) (by norm_num)
  have t20 := rpow_neg_five_halves_le (19 + 1) (by norm_num) 4.4721 (by norm_num) (by norm_num)
  norm_num at t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 ⊢
  linarith

/-- The bound the paper writes as `ζ(5/2) < 1.342`, for the real series `∑_{m≥1} m^{-5/2}`. -/
theorem zeta52_series_lt : ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) < 1.342 := by
  have hsum := summable_shift
  rw [← hsum.sum_add_tsum_nat_add 20]
  have htail : ∑' i : ℕ, (((i + 20 : ℕ) : ℝ) + 1) ^ (-(5 / 2 : ℝ)) ≤
      (2 / 3) * (20 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
    intro n
    have h := tail_le 20 (by norm_num) n
    refine le_of_eq_of_le ?_ h
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    push_cast
    ring
  have h20 := twenty_rpow
  have hp := partial20
  have : (2 / 3 : ℝ) * (1 / (20 * 4.4721)) ≤ 0.0074537 := by norm_num
  have hpos : 0 ≤ (20 : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  simp only [Nat.cast_add] at htail ⊢
  nlinarith

/-- Link to Mathlib's `riemannZeta`: `ζ(5/2)` is the real series above, so `ζ(5/2) < 1.342`. -/
theorem riemannZeta_five_halves_lt : (riemannZeta (5 / 2 : ℂ)).re < 1.342 := by
  have hs : 1 < (5 / 2 : ℂ).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (5 / 2 : ℂ) =
      ((((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) := by
    intro n
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [Complex.ofReal_cpow hpos]
    push_cast
    rw [Complex.cpow_neg, one_div]
  rw [tsum_congr hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact zeta52_series_lt

end SFLean.Normal.Zeta

namespace SFLean.Normal
/-- P2 discharges the zeta node, including the complex-series identification. -/
theorem node_n7b : NodeN7bStatement :=
  ⟨Zeta.summable_shift, Zeta.zeta52_series_lt, Zeta.riemannZeta_five_halves_lt⟩
end SFLean.Normal
