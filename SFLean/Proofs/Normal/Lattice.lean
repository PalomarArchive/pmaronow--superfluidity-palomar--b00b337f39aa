module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Port of L4 probe P3, manuscript edaf382. -/

open Finset

namespace SFLean.Normal.Lattice

theorem mem_box {n : ℕ} {k : Fin 3 → ℤ} : k ∈ box n ↔ supNorm k ≤ n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, supNorm, Finset.sup_le_iff,
    Finset.mem_univ, true_implies]
  constructor
  · intro h i; have := h i; omega
  · intro h i; have := h i; omega

theorem card_box (n : ℕ) : (box n).card = (2 * n + 1) ^ 3 := by
  rw [box, Fintype.card_piFinset_const, Int.card_Icc]
  have : ((n : ℤ) + 1 - -(n : ℤ)) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

theorem box_mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n :=
  fun _ hk => mem_box.mpr ((mem_box.mp hk).trans h)

theorem mem_shell {n : ℕ} {k : Fin 3 → ℤ} : k ∈ shell n ↔ supNorm k = n := by
  simp only [shell, Finset.mem_filter, mem_box]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h.le, h⟩

theorem shell_eq (n : ℕ) (hn : 1 ≤ n) : shell n = box n \ box (n - 1) := by
  ext k
  simp only [mem_shell, Finset.mem_sdiff, mem_box]
  omega

/-- Paper: there are `24n²+2` points `k ∈ ℤ³` with `|k|_∞ = n ≥ 1`. -/
theorem card_shell (n : ℕ) (hn : 1 ≤ n) : (shell n).card = 24 * n ^ 2 + 2 := by
  rw [shell_eq n hn, Finset.card_sdiff_of_subset (box_mono (Nat.sub_le n 1)), card_box, card_box]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : (2 * m + 1) ^ 3 + (24 * (m + 1) ^ 2 + 2) = (2 * (m + 1) + 1) ^ 3 := by ring
  omega

/-- `|k| ≥ |k|_∞`. -/
theorem supNorm_le_eucl (k : Fin 3 → ℤ) : (supNorm k : ℝ) ≤ eucl k := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => (k i).natAbs)
  apply Real.le_sqrt_of_sq_le
  rw [supNorm, hj, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  exact Finset.single_le_sum (f := fun i => ((k i : ℝ)) ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j)

/-- `∑_{n≥0} n² qⁿ = q(1+q)/(1-q)³`. -/
theorem hasSum_sq_geom {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * q ^ n) (q * (1 + q) / (1 - q) ^ 3) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h := hasSum_pow_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hq
  convert h using 1
  have hne : (1 - q) ≠ 0 := by linarith
  have h21 : Nat.stirlingSecond 2 1 = 1 := by decide
  have h22 : Nat.stirlingSecond 2 2 = 1 := by decide
  have h20 : Nat.stirlingSecond 2 0 = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, h21, h22, h20]
  field_simp
  ring

/-- The lattice sum: `∑_{k≠0} e^{-c|k|} ≤ 26 q(1+q)/(1-q)³` with `q = e^{-c}`, `c > 0`. -/
theorem lattice_sum (c : ℝ) (hc : 0 < c) :
    ∑' k : (Fin 3 → ℤ), (if k = 0 then 0 else ENNReal.ofReal (Real.exp (-c * eucl k))) ≤
      ENNReal.ofReal (26 * (Real.exp (-c) * (1 + Real.exp (-c)) / (1 - Real.exp (-c)) ^ 3)) := by
  set q := Real.exp (-c) with hqdef
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hqdef, Real.exp_lt_one_iff]; linarith
  rw [← ENNReal.tsum_fiberwise _ supNorm]
  have hinner : ∀ n : ℕ, ∑' b : (supNorm ⁻¹' {n}),
      (if (b : Fin 3 → ℤ) = 0 then 0 else ENNReal.ofReal (Real.exp (-c * eucl b))) ≤
      ENNReal.ofReal (26 * ((n : ℝ) ^ 2 * q ^ n)) := by
    intro n
    have hset : supNorm ⁻¹' {n} = ((shell n : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)) := by
      ext k; simp [mem_shell]
    rw [hset, Finset.tsum_subtype' (shell n)
      (fun b => if b = 0 then 0 else ENNReal.ofReal (Real.exp (-c * eucl b)))]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- the only point with `|k|_∞ = 0` is `0`
      apply le_of_eq_of_le (b := 0) _ (by simp)
      apply Finset.sum_eq_zero
      intro k hk
      have hk0 : k = 0 := by
        funext i
        have h := mem_shell.mp hk
        have : (k i).natAbs ≤ supNorm k := Finset.le_sup (f := fun i => (k i).natAbs)
          (Finset.mem_univ i)
        simp only [Pi.zero_apply]
        omega
      simp [hk0]
    · have hbound : ∀ k ∈ shell n,
          (if k = 0 then 0 else ENNReal.ofReal (Real.exp (-c * eucl k))) ≤ ENNReal.ofReal (q ^ n) := by
        intro k hk
        split_ifs
        · simp
        · apply ENNReal.ofReal_le_ofReal
          rw [hqdef, ← Real.exp_nat_mul, Real.exp_le_exp]
          have h1 := supNorm_le_eucl k
          rw [mem_shell.mp hk] at h1
          nlinarith
      calc ∑ k ∈ shell n, (if k = 0 then 0 else ENNReal.ofReal (Real.exp (-c * eucl k)))
          ≤ ∑ _k ∈ shell n, ENNReal.ofReal (q ^ n) := Finset.sum_le_sum hbound
        _ = (shell n).card * ENNReal.ofReal (q ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((24 * (n : ℝ) ^ 2 + 2) * q ^ n) := by
          rw [card_shell n hn, ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← ENNReal.ofReal_natCast]
          push_cast
          rfl
        _ ≤ ENNReal.ofReal (26 * ((n : ℝ) ^ 2 * q ^ n)) := by
          apply ENNReal.ofReal_le_ofReal
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
          have h2 : (24 * (n : ℝ) ^ 2 + 2) ≤ 26 * (n : ℝ) ^ 2 := by nlinarith
          calc (24 * (n : ℝ) ^ 2 + 2) * q ^ n ≤ 26 * (n : ℝ) ^ 2 * q ^ n :=
                mul_le_mul_of_nonneg_right h2 hqn
            _ = 26 * ((n : ℝ) ^ 2 * q ^ n) := by ring
  calc ∑' n : ℕ, ∑' b : (supNorm ⁻¹' {n}),
        (if (b : Fin 3 → ℤ) = 0 then 0 else ENNReal.ofReal (Real.exp (-c * eucl b)))
      ≤ ∑' n : ℕ, ENNReal.ofReal (26 * ((n : ℝ) ^ 2 * q ^ n)) := ENNReal.tsum_le_tsum hinner
    _ = ENNReal.ofReal (∑' n : ℕ, 26 * ((n : ℝ) ^ 2 * q ^ n)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        ((hasSum_sq_geom hq0 hq1).summable.mul_left 26)]
    _ = ENNReal.ofReal (26 * (q * (1 + q) / (1 - q) ^ 3)) := by
      rw [tsum_mul_left, (hasSum_sq_geom hq0 hq1).tsum_eq]

end SFLean.Normal.Lattice

namespace SFLean.Normal
/-- P3 discharges the complete lattice node. -/
theorem node_n6 : NodeN6Statement :=
  ⟨Lattice.card_shell, fun _ h0 h1 => Lattice.hasSum_sq_geom h0 h1, Lattice.lattice_sum⟩
end SFLean.Normal
