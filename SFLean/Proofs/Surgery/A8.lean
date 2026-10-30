module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scalar estimates for surgery

Source: Aronow–Lopatto, commit `edaf382`, `06-surgery.tex`, Lemma 7.12
(`lem:surgery-labels`), lines 468–480, and Theorem 7.14 (`thm:surgery`),
Step 6, lines 617–624. Target: L3, node A8.
Reading: all four clauses use exactly the frozen parameter ranges.
-/

namespace SFLean.Surgery

/-- Lemma 7.12: the local encounter loss has an exponential upper bound. -/
theorem encounter_loss_le_exp (η : ℝ) (J : ℕ) (hη : 0 ≤ η) (hhalf : η ≤ 1 / 2) :
    encounterLoss η J ≤ Real.exp (8 * η * J) := by
  have hbase : 0 < 1 - η := by linarith
  have hinv : (1 - η)⁻¹ ≤ 1 + 2 * η := by
    apply (inv_le_iff_one_le_mul₀ hbase).2
    nlinarith
  have hexp : (1 - η)⁻¹ ≤ Real.exp (2 * η) :=
    hinv.trans (by simpa [add_comm] using Real.add_one_le_exp (2 * η))
  calc
    encounterLoss η J = ((1 - η)⁻¹) ^ (4 * J) := by
      rw [encounterLoss, inv_pow]
    _ ≤ (Real.exp (2 * η)) ^ (4 * J) :=
      pow_le_pow_left₀ (inv_nonneg.mpr hbase.le) hexp _
    _ = Real.exp (8 * η * J) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

/-- Lemma 7.12: compare positive counts with any natural count-change budget. -/
theorem count_ratio_le_exp (n n' mstar k : ℕ) (_hn : 0 < n) (hm : 0 < mstar)
    (hmn : mstar ≤ n') (hnk : n ≤ n' + k) :
    (n : ℝ) / n' ≤ Real.exp ((k : ℝ) / mstar) := by
  have hmpos : (0 : ℝ) < mstar := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < n' := by exact_mod_cast lt_of_lt_of_le hm hmn
  have hmnreal : (mstar : ℝ) ≤ n' := by exact_mod_cast hmn
  have hnkreal : (n : ℝ) ≤ n' + k := by exact_mod_cast hnk
  calc
    (n : ℝ) / n' ≤ ((n' : ℝ) + k) / n' :=
      div_le_div_of_nonneg_right hnkreal hnpos.le
    _ = 1 + (k : ℝ) / n' := by rw [add_div, div_self hnpos.ne']
    _ ≤ 1 + (k : ℝ) / mstar := by
      simpa [add_comm] using
        add_le_add_left (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hmpos hmnreal) 1
    _ ≤ Real.exp ((k : ℝ) / mstar) := by
      simpa [add_comm] using Real.add_one_le_exp ((k : ℝ) / mstar)

/-- Lemma 7.12: the binomial factor is bounded by its exponential envelope. -/
theorem binomial_le_exp (x : ℝ) (J : ℕ) (hx : 0 ≤ x) :
    (1 + x) ^ J ≤ Real.exp (x * J) := by
  calc
    (1 + x) ^ J ≤ (Real.exp x) ^ J :=
      pow_le_pow_left₀ (by linarith) (by simpa [add_comm] using Real.add_one_le_exp x) J
    _ = Real.exp (x * J) := by rw [← Real.exp_nat_mul, mul_comm]

/-- Theorem 7.14, Step 6: positivity and the scalar exponential comparison. -/
theorem step6_scalar_estimate (ε₀ x : ℝ) (hε : 0 < ε₀) (hx : ε₀ ≤ x) :
    0 < 1 - Real.exp (-2 * ε₀) ∧
      Real.exp x * (1 - Real.exp (-2 * ε₀)) ≤ Real.exp (2 * x) - 1 := by
  have hxpos : 0 < x := hε.trans_le hx
  have hfactor : 0 < 1 - Real.exp (-2 * ε₀) := by
    have hlt : Real.exp (-2 * ε₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  refine ⟨hfactor, ?_⟩
  have hneg : Real.exp (-2 * x) ≤ Real.exp (-2 * ε₀) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp : Real.exp x ≤ Real.exp (2 * x) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    Real.exp x * (1 - Real.exp (-2 * ε₀)) ≤
        Real.exp (2 * x) * (1 - Real.exp (-2 * ε₀)) :=
      mul_le_mul_of_nonneg_right hexp hfactor.le
    _ ≤ Real.exp (2 * x) * (1 - Real.exp (-2 * x)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = Real.exp (2 * x) - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      simp

/-- All four frozen scalar clauses of node A8. -/
theorem node_a8 : NodeA8Statement :=
  ⟨encounter_loss_le_exp, count_ratio_le_exp, binomial_le_exp, step6_scalar_estimate⟩

end SFLean.Surgery
