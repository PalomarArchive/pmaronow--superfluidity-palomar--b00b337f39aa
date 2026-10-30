module

public import SFLean.Full.Normal.TraceNodes
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

noncomputable section
open scoped ENNReal BigOperators

namespace SFLean.Full.W.NIX018

/-- Gaussian decay gives an ordinary convergent series on the integer lattice. -/
lemma summable_int_gaussian {a : ℝ} (ha : 0 < a) :
    Summable (fun z : ℤ => Real.exp (-a * (z : ℝ) ^ 2)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos ha)
    intro n
    exact_mod_cast (show n ≤ n ^ 2 by nlinarith)
  apply Summable.of_nat_of_neg <;> simpa using hn

/-- Nonnegative product sums factor without a convergence assumption. -/
lemma tsum_fin_prod (n : ℕ) (f : ℤ → ℝ≥0∞) :
    (∑' k : Fin n → ℤ, ∏ i, f (k i)) = (∑' z, f z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (∑' k : Fin (n + 1) → ℤ, ∏ i, f (k i)) =
          ∑' z : ℤ, ∑' k : Fin n → ℤ, f z * ∏ i, f (k i) := by
        rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).tsum_eq,
          ENNReal.tsum_prod']
        apply tsum_congr
        intro z
        apply tsum_congr
        intro k
        simp [Fin.prod_univ_succ, Fin.consEquiv]
      _ = (∑' z, f z) ^ (n + 1) := by
        simp_rw [ENNReal.tsum_mul_left, ih]
        rw [ENNReal.tsum_mul_right, pow_succ']

lemma gaussian_lattice_factor (n : ℕ) (a : ℝ) :
    (∑' k : Fin n → ℤ, ENNReal.ofReal (Real.exp (-a * ∑ i, (k i : ℝ) ^ 2))) =
      (∑' z : ℤ, ENNReal.ofReal (Real.exp (-a * (z : ℝ) ^ 2))) ^ n := by
  simp_rw [Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  exact tsum_fin_prod n (fun z => ENNReal.ofReal (Real.exp (-a * (z : ℝ) ^ 2)))

lemma poisson_ennreal {a : ℝ} (ha : 0 < a) :
    (∑' z : ℤ, ENNReal.ofReal (Real.exp (-Real.pi * a * (z : ℝ) ^ 2))) =
      ENNReal.ofReal (1 / Real.sqrt a) *
        ∑' z : ℤ, ENNReal.ofReal (Real.exp (-Real.pi / a * (z : ℝ) ^ 2)) := by
  have h := congrArg ENNReal.ofReal (Real.tsum_exp_neg_mul_int_sq ha)
  rw [← Real.sqrt_eq_rpow, ENNReal.ofReal_mul (by positivity)] at h
  have hs : Summable (fun z : ℤ => Real.exp (-Real.pi * a * (z : ℝ) ^ 2)) := by
    simpa only [neg_mul] using summable_int_gaussian (mul_pos Real.pi_pos ha)
  have ht : Summable (fun z : ℤ => Real.exp (-Real.pi / a * (z : ℝ) ^ 2)) := by
    simpa only [neg_mul, neg_div] using summable_int_gaussian (div_pos Real.pi_pos ha)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) hs,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) ht] at h
  exact h

lemma momentum_norm_sq (L : SFLean.Full.Operators.Length) (k : Fin 3 → ℤ) :
    ‖SFLean.Full.Normal.momentum L k‖ ^ 2 =
      (2 * Real.pi / L.val) ^ 2 * SFLean.Normal.zsq k := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i, ((2 * Real.pi / L.val) * (k i : ℝ)) ^ 2) = _
  simp only [SFLean.Normal.zsq, mul_pow, Finset.mul_sum]

lemma freeHeat_factor (L : SFLean.Full.Operators.Length) (β : ℝ) :
    SFLean.Full.Normal.freeHeat L β =
      (∑' z : ℤ, ENNReal.ofReal (Real.exp (-(β * (2 * Real.pi / L.val) ^ 2) *
        (z : ℝ) ^ 2))) ^ 3 := by
  unfold SFLean.Full.Normal.freeHeat
  simp_rw [momentum_norm_sq, ← mul_assoc]
  simpa only [neg_mul, SFLean.Normal.zsq] using
    gaussian_lattice_factor 3 (β * (2 * Real.pi / L.val) ^ 2)

/-- The one-coordinate Poisson identity with the manuscript's length and time scaling. -/
lemma coordinate_poisson (L : SFLean.Full.Operators.Length) (β : ℝ) (hβ : 0 < β) :
    (∑' z : ℤ, ENNReal.ofReal (Real.exp (-(β * (2 * Real.pi / L.val) ^ 2) *
      (z : ℝ) ^ 2))) =
      ENNReal.ofReal (L.val / SFLean.Normal.lam β) *
        ∑' z : ℤ, ENNReal.ofReal (Real.exp (-L.val ^ 2 * (z : ℝ) ^ 2 / (4 * β))) := by
  have hL := L.property
  let a := 4 * Real.pi * β / L.val ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hscale : -Real.pi * a = -β * (2 * Real.pi / L.val) ^ 2 := by
    dsimp [a]
    field_simp
    ring
  have hdual : -Real.pi / a = -L.val ^ 2 / (4 * β) := by
    dsimp [a]
    field_simp
  have hpref : 1 / Real.sqrt a = L.val / SFLean.Normal.lam β := by
    dsimp [a, SFLean.Normal.lam]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq L.property.le, one_div_div]
  have h := poisson_ennreal ha
  rw [hscale, hdual, hpref] at h
  simpa only [neg_mul, div_mul_eq_mul_div] using h

lemma freeHeat_ne_top (L : SFLean.Full.Operators.Length) (β : ℝ) (hβ : 0 < β) :
    SFLean.Full.Normal.freeHeat L β ≠ ⊤ := by
  rw [freeHeat_factor]
  apply ENNReal.pow_ne_top
  apply Summable.tsum_ofReal_ne_top
  apply summable_int_gaussian
  exact mul_pos hβ (sq_pos_of_pos
    (div_pos (mul_pos (by norm_num) Real.pi_pos) L.property))

lemma liftedHeat_factor (L : SFLean.Full.Operators.Length) (β : ℝ) (_hβ : 0 < β) :
    (∑' k : Fin 3 → ℤ, ENNReal.ofReal
      (Real.exp (-L.val ^ 2 * SFLean.Normal.zsq k / (4 * β)))) =
      (∑' z : ℤ, ENNReal.ofReal
        (Real.exp (-L.val ^ 2 * (z : ℝ) ^ 2 / (4 * β)))) ^ 3 := by
  calc
    _ = ∑' k : Fin 3 → ℤ, ENNReal.ofReal
        (Real.exp (-(L.val ^ 2 / (4 * β)) * ∑ i, (k i : ℝ) ^ 2)) := by
      apply tsum_congr
      intro k
      congr 2
      unfold SFLean.Normal.zsq
      ring
    _ = (∑' z : ℤ, ENNReal.ofReal
        (Real.exp (-(L.val ^ 2 / (4 * β)) * (z : ℝ) ^ 2))) ^ 3 :=
      gaussian_lattice_factor 3 _
    _ = _ := by
      congr 1
      apply tsum_congr
      intro z
      congr 2
      ring

/-- The full Fourier heat sum is finite and equals the full lifted Gaussian sum. -/
theorem PoissonHeatIdentityStatement_holds :
    SFLean.Full.Normal.PoissonHeatIdentityStatement := by
  intro L β hβ
  refine ⟨freeHeat_ne_top L β hβ, ?_⟩
  have hc : 0 ≤ L.val / SFLean.Normal.lam β :=
    div_nonneg L.property.le (Real.sqrt_nonneg _)
  rw [freeHeat_factor, coordinate_poisson L β hβ, mul_pow,
    ← ENNReal.ofReal_pow hc 3, div_pow, ← liftedHeat_factor L β hβ]

end SFLean.Full.W.NIX018
