module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Nonnegative lattice and cycle-length estimates for Theorem 4.5. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Normal

theorem finite_phase_lattice (h6 : NodeN6Statement) (hn : NodeNumericsStatement)
    (c : ℝ) (hc : 1 ≤ c) :
    (∑' k : Z3, if k = 0 then 0 else ENNReal.ofReal (Real.exp (-c * eucl k))) ≤
      ENNReal.ofReal (140.9 * Real.exp (-c)) := by
  have hq : Real.exp (-c) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hq1 : Real.exp (-1) < 1 := by
    simpa using Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
  have hd : 0 < 1 - Real.exp (-c) := by linarith
  have hd0 : 0 < 1 - Real.exp (-1) := by linarith
  have hr : (1 + Real.exp (-c)) / (1 - Real.exp (-c)) ^ 3 ≤
      (1 + Real.exp (-1)) / (1 - Real.exp (-1)) ^ 3 := by
    gcongr
  refine (h6.2.2 c (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    26 * (Real.exp (-c) * (1 + Real.exp (-c)) / (1 - Real.exp (-c)) ^ 3) =
        (26 * ((1 + Real.exp (-c)) / (1 - Real.exp (-c)) ^ 3)) *
          Real.exp (-c) := by ring
    _ ≤ (26 * ((1 + Real.exp (-1)) / (1 - Real.exp (-1)) ^ 3)) *
          Real.exp (-c) := by gcongr
    _ ≤ 140.9 * Real.exp (-c) := by
      exact mul_le_mul_of_nonneg_right (by simpa [mul_div_assoc] using hn.1)
        (Real.exp_pos _).le

theorem finite_phase_zeta (hz : NodeZetaStatement) (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, ENNReal.ofReal ((m : ℝ) ^ (-(5 / 2 : ℝ)))) ≤
      ENNReal.ofReal 1.342 := by
  have hs : Summable (fun m : ℕ => (m : ℝ) ^ (-(5 / 2 : ℝ))) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one] using hz.1
  have ht : (∑' m : ℕ, (m : ℝ) ^ (-(5 / 2 : ℝ))) < 1.342 := by
    rw [hs.tsum_eq_zero_add]
    simpa using hz.2.1
  refine (ENNReal.sum_le_tsum _).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _) hs]
  exact ENNReal.ofReal_le_ofReal ht.le

theorem finite_phase_heat_term (h7 : NodeN7cStatement) (m : ℕ) (L β z : ℝ)
    (k : Z3) (hm : 1 ≤ m) (hL : 0 < L) (hβ : 0 < β) (hz : z ∈ Ioo 0 1) :
    z ^ m / m * (L ^ 3 * heat (m * β) (L ^ 2 * zsq k)) ≤
      ((L / lam β) ^ 3 * (m : ℝ) ^ (-(5 / 2 : ℝ))) *
        Real.exp (-(Real.sqrt (Real.log (1 / z) / (2 * β)) * L * eucl k)) := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp : (m : ℝ) ^ (-(3 / 2 : ℝ)) / m = (m : ℝ) ^ (-(5 / 2 : ℝ)) := by
    calc
      _ = (m : ℝ) ^ (-(3 / 2 : ℝ)) / (m : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (m : ℝ) ^ (-(3 / 2 : ℝ) - 1) := (Real.rpow_sub hm0 _ _).symm
      _ = _ := by norm_num
  have hsep := h7.2 m L β z k hm hL hβ hz
  have hzhalf : z ^ ((m : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hz.1.le hz.2.le (by positivity)
  have he : z ^ m * Real.exp (-(L ^ 2 * zsq k) / (4 * m * β)) ≤
      Real.exp (-(Real.sqrt (Real.log (1 / z) / (2 * β)) * L * eucl k)) :=
    hsep.trans (by simpa using mul_le_mul_of_nonneg_right hzhalf (Real.exp_pos _).le)
  have hlam : 0 < lam β := by
    unfold lam
    positivity
  rw [h7.1 m L β k hm hL hβ]
  calc
    _ = ((L / lam β) ^ 3 * (m : ℝ) ^ (-(5 / 2 : ℝ))) *
        (z ^ m * Real.exp (-(L ^ 2 * zsq k) / (4 * m * β))) := by
      rw [← hp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem finite_phase_sum_bound (h6 : NodeN6Statement) (hn : NodeNumericsStatement)
    (hzeta : NodeZetaStatement) (h7 : NodeN7cStatement)
    (N : ℕ) (L β z : ℝ) (hL : 0 < L) (hβ : 0 < β) (hz : z ∈ Ioo 0 1)
    (hc : 1 ≤ Real.sqrt (Real.log (1 / z) / (2 * β)) * L) :
    (∑ m ∈ Finset.Icc 1 N, ENNReal.ofReal (z ^ m / m) *
      ∑' k : Z3, if k = 0 then 0 else
        ENNReal.ofReal (L ^ 3 * heat (m * β) (L ^ 2 * zsq k))) ≤
      ENNReal.ofReal (190 * (L / lam β) ^ 3 *
        Real.exp (-(Real.sqrt (Real.log (1 / z) / (2 * β)) * L))) := by
  classical
  let c := Real.sqrt (Real.log (1 / z) / (2 * β)) * L
  let A := (L / lam β) ^ 3
  let B := ∑' k : Z3, if k = 0 then 0 else ENNReal.ofReal (Real.exp (-c * eucl k))
  have hA : 0 ≤ A := by dsimp [A, lam]; positivity
  have hB : B ≤ ENNReal.ofReal (140.9 * Real.exp (-c)) :=
    finite_phase_lattice h6 hn c hc
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 N,
        (ENNReal.ofReal A * ENNReal.ofReal ((m : ℝ) ^ (-(5 / 2 : ℝ)))) * B := by
      apply Finset.sum_le_sum
      intro m hm
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, if_false]
        rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hz.1.le m) (Nat.cast_nonneg m)),
          ← ENNReal.ofReal_mul hA,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        simpa [A, c, neg_mul] using finite_phase_heat_term h7 m L β z k
          (Finset.mem_Icc.mp hm).1 hL hβ hz
    _ = ENNReal.ofReal A * (∑ m ∈ Finset.Icc 1 N,
        ENNReal.ofReal ((m : ℝ) ^ (-(5 / 2 : ℝ)))) * B := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal 1.342 *
        ENNReal.ofReal (140.9 * Real.exp (-c)) := by
      gcongr
      exact finite_phase_zeta hzeta N
    _ = ENNReal.ofReal (A * (1.342 * 140.9) * Real.exp (-c)) := by
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left hn.2.1.le hA
      have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-c)).le
      convert hh' using 1 <;> dsimp [A, c] <;> ring

end SFLean.Normal
