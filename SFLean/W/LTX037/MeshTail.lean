module

public import SFLean.W.LTX037.ResidualMoment
public import OAI.Analysis.HardSphere.Bridges.MeshLegHit

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Defs.Paths SFLean.Full.Torus

namespace SFLean.Full.W.LTX037

theorem inverse_heat_tsum (k : ℕ) (hk : 0 < k) (τ : ℝ) (hτ : 0 < τ) :
    (∑' n : ℕ, if k ≤ n then 1/((n : ℝ)*τ*Real.sqrt ((n : ℝ)*τ)) else 0) ≤
      3/(τ*Real.sqrt ((k : ℝ)*τ)) := by
  let f (n : ℕ) := 1/((n : ℝ)*τ*Real.sqrt ((n : ℝ)*τ))
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have htail : (∑' n : ℕ, f (k+n+1)) ≤ 2/(τ*Real.sqrt ((k : ℝ)*τ)) := by
    apply Real.tsum_le_of_sum_range_le (fun n => hf _)
    intro n
    exact OAI.HardSphere.Bridge.inverse_heat_tail n k hk hτ
  have htailsum : Summable (fun n : ℕ => f (k+n+1)) :=
    summable_of_sum_range_le (fun n => hf _)
      (fun n => OAI.HardSphere.Bridge.inverse_heat_tail n k hk hτ)
  have hshift : Summable (fun n => f (k+n)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_assoc] using htailsum
  let g (n : ℕ) := if k ≤ n then f n else 0
  have hg : Summable g := by
    rw [← summable_nat_add_iff k]
    simpa [g, Nat.add_comm] using hshift
  have hfirst : ∑ n ∈ Finset.range k, g n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hn))
  have hsplit : (∑' n, g n) = f k + ∑' n, f (k+n+1) := by
    have h₁ := hg.sum_add_tsum_nat_add k
    have h₂ := hshift.sum_add_tsum_nat_add 1
    simp only [hfirst, zero_add, g, Nat.le_add_left, ite_true] at h₁
    simp only [Finset.sum_range_one, Nat.add_zero] at h₂
    rw [← h₁]
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h₂.symm
  rw [show (fun n => if k ≤ n then 1/((n : ℝ)*τ*Real.sqrt ((n : ℝ)*τ)) else 0) = g
    from rfl, hsplit]
  have hkp : 0 < (k : ℝ)*τ := mul_pos (Nat.cast_pos.mpr hk) hτ
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfirstBound : f k ≤ 1/(τ*Real.sqrt ((k : ℝ)*τ)) := by
    apply one_div_le_one_div_of_le (mul_pos hτ (Real.sqrt_pos.mpr hkp))
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  calc
    f k + ∑' n, f (k+n+1) ≤ 1/(τ*Real.sqrt ((k : ℝ)*τ)) +
        2/(τ*Real.sqrt ((k : ℝ)*τ)) := add_le_add hfirstBound htail
    _ = _ := by ring

theorem inverse_three_halves (x : ℝ) (hx : 0 < x) :
    x^(-3/2 : ℝ) = 1/(x*Real.sqrt x) := by
  rw [show (-3/2 : ℝ) = -(1+1/2) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

theorem MeshTailStatement_holds : MeshTailStatement := by
  intro τ h hτ hh _
  let k := ⌈h/(2*τ)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos hh (mul_pos (by norm_num) hτ))
  have hceil : h/(2*τ) ≤ (k : ℝ) := Nat.le_ceil _
  have hlow : h/2 ≤ (k : ℝ)*τ := by
    have hx := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hτ)).mp hceil
    linarith
  have hden : 0 < τ*Real.sqrt (h/2) := mul_pos hτ (Real.sqrt_pos.mpr (by positivity))
  calc
    (∑' n : ℕ, if k ≤ n then ((n : ℝ)*τ)^(-3/2 : ℝ) else 0) =
        ∑' n : ℕ, if k ≤ n then 1/((n : ℝ)*τ*Real.sqrt ((n : ℝ)*τ)) else 0 := by
      apply tsum_congr
      intro n
      split_ifs with hn
      · exact inverse_three_halves _ (mul_pos (Nat.cast_pos.mpr (hk.trans_le hn)) hτ)
      · rfl
    _ ≤ 3/(τ*Real.sqrt ((k : ℝ)*τ)) := inverse_heat_tsum k hk τ hτ
    _ ≤ 3/(τ*Real.sqrt (h/2)) :=
      div_le_div_of_nonneg_left (by norm_num) hden
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlow) hτ.le)
    _ = 3*Real.sqrt 2/(τ*Real.sqrt h) := by
      rw [Real.sqrt_div hh.le]
      field_simp

end SFLean.Full.W.LTX037
