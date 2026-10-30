module

public import SFLean.Full.Defs.Paths.BridgeNodes
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal

namespace SFLean.Full.W.PATH009

open SFLean.Full.Defs.Paths

lemma integer_exp_summable (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * |(k : ℝ)|)) := by
  have h : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    simpa only [mul_comm] using
      Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
  apply Summable.of_nat_of_neg_add_one
  · simpa only [Int.cast_natCast, Nat.abs_cast] using h
  · convert (summable_nat_add_iff 1).mpr h using 1
    ext n
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), Nat.cast_add, Nat.cast_one]

lemma lattice_product_sum (n : ℕ) (f : ℤ → ℝ≥0∞) :
    (∑' k : Fin n → ℤ, ∏ i, f (k i)) = (∑' k, f k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ih, ENNReal.tsum_mul_right, pow_succ']

lemma shifted_square_lower (u x : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    |x| - 2 ≤ (u + x) ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    nlinarith [sq_nonneg (u + x - 1 / 2)]
  · rw [abs_of_nonpos hx]
    nlinarith [sq_nonneg (u + x + 1 / 2)]

lemma heat_density_cube_bound (L : Length) (β : Duration) (u : R3)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (k : Fin 3 → ℤ) :
    heatDensity β (L.val • (u + integerVector k)) ≤
      (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) *
        Real.exp (6 * (L.val ^ 2 / (4 * β.val)))) *
        ∏ i, Real.exp (-(L.val ^ 2 / (4 * β.val)) * |(k i : ℝ)|) := by
  let c : ℝ := L.val ^ 2 / (4 * β.val)
  have hβ : 0 < β.val := β.property
  have hc : 0 < c := div_pos (sq_pos_of_pos L.property) (mul_pos (by norm_num) hβ)
  have hbase : 0 < 4 * Real.pi * β.val := mul_pos (mul_pos (by norm_num) Real.pi_pos) hβ
  have hs : (∑ i, (|(k i : ℝ)| - 2)) ≤ ∑ i, (u i + (k i : ℝ)) ^ 2 :=
    Finset.sum_le_sum fun i _ => shifted_square_lower (u i) (k i) (hu i).1 (hu i).2
  have hn : ‖L.val • (u + integerVector k)‖ ^ 2 =
      L.val ^ 2 * ∑ i, (u i + (k i : ℝ)) ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]
    rfl
  have he : -‖L.val • (u + integerVector k)‖ ^ 2 / (4 * β.val) ≤
      6 * c + ∑ i, -c * |(k i : ℝ)| := by
    rw [hn]
    calc
      _ = -c * ∑ i, (u i + (k i : ℝ)) ^ 2 := by dsimp [c]; ring
      _ ≤ -c * ∑ i, (|(k i : ℝ)| - 2) :=
        mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hc.le)
      _ = _ := by
        rw [Finset.mul_sum]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib]
        simp
        ring
  calc
    heatDensity β (L.val • (u + integerVector k)) ≤
        Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) *
          Real.exp (6 * c + ∑ i, -c * |(k i : ℝ)|) := by
      unfold heatDensity
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Real.rpow_nonneg hbase.le _)
    _ = _ := by rw [Real.exp_add, Real.exp_sum]; ring

lemma fundamental_cube_reduction (L : Length) (z : R3) :
    ∃ n : Fin 3 → ℤ, ∃ u : R3, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      ∀ k : Fin 3 → ℤ, z + L.val • integerVector (k - n) = L.val • (u + integerVector k) := by
  let n : Fin 3 → ℤ := fun i => ⌊z i / L.val⌋
  let u : R3 := WithLp.toLp 2 (fun i => z i / L.val - (n i : ℝ))
  refine ⟨n, u, ?_, ?_⟩
  · intro i
    change 0 ≤ z i / L.val - (⌊z i / L.val⌋ : ℝ) ∧
      z i / L.val - (⌊z i / L.val⌋ : ℝ) ≤ 1
    constructor
    · exact sub_nonneg.mpr (Int.floor_le _)
    · linarith [Int.lt_floor_add_one (z i / L.val)]
  · intro k
    ext i
    change z i + L.val * ((k i - n i : ℤ) : ℝ) =
      L.val * ((z i / L.val - (n i : ℝ)) + (k i : ℝ))
    rw [Int.cast_sub]
    field_simp [ne_of_gt L.property]
    ring

theorem GaussianLatticeBoundStatement_holds : SFLean.Full.Defs.Paths.GaussianLatticeBoundStatement := by
  intro L β
  let c : ℝ := L.val ^ 2 / (4 * β.val)
  let A : ℝ := Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ) * Real.exp (6 * c)
  let f : ℤ → ℝ := fun k => Real.exp (-c * |(k : ℝ)|)
  let S : ℝ := ∑' k, f k
  have hβ : 0 < β.val := β.property
  have hc : 0 < c := div_pos (sq_pos_of_pos L.property) (mul_pos (by norm_num) hβ)
  have hbase : 0 < 4 * Real.pi * β.val := mul_pos (mul_pos (by norm_num) Real.pi_pos) hβ
  have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)
  have hf : Summable f := integer_exp_summable c hc
  have hf₀ : ∀ k, 0 ≤ f k := fun k => Real.exp_nonneg _
  have hS : 0 ≤ S := tsum_nonneg hf₀
  refine ⟨A * S ^ 3 + 1, by positivity, ?_⟩
  intro z
  obtain ⟨n, u, hu, hshift⟩ := fundamental_cube_reduction L z
  calc
    _ = ∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity β
        (z + L.val • integerVector (k - n))) :=
      ((Equiv.subRight n).tsum_eq (fun k : Fin 3 → ℤ =>
        ENNReal.ofReal (heatDensity β (z + L.val • integerVector k)))).symm
    _ = ∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity β
        (L.val • (u + integerVector k))) := by simp_rw [hshift]
    _ ≤ ∑' k : Fin 3 → ℤ, ENNReal.ofReal A * ∏ i, ENNReal.ofReal (f (k i)) := by
      apply ENNReal.tsum_le_tsum
      intro k
      calc
        _ ≤ ENNReal.ofReal (A * ∏ i, f (k i)) :=
          ENNReal.ofReal_le_ofReal (heat_density_cube_bound L β u hu k)
        _ = _ := by
          rw [ENNReal.ofReal_mul hA.le,
            ENNReal.ofReal_prod_of_nonneg (fun i _ => hf₀ (k i))]
    _ = ENNReal.ofReal (A * S ^ 3) := by
      rw [ENNReal.tsum_mul_left, lattice_product_sum 3 (fun k => ENNReal.ofReal (f k))]
      rw [← ENNReal.ofReal_tsum_of_nonneg hf₀ hf, ← ENNReal.ofReal_pow hS,
        ← ENNReal.ofReal_mul hA.le]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end SFLean.Full.W.PATH009
