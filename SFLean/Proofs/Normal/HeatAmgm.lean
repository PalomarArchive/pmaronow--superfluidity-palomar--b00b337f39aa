module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Theorem 4.5 (`thm:normal-finite`), heat scaling and AM–GM separation.
Source: manuscript edaf382, `03b-normal.tex:153–163`. Target: Normal, node N7c.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace SFLean.Normal
namespace HeatAmgm

/-- The inverse wavelength cubed is the heat prefactor at inverse temperature β. -/
theorem heat_prefactor (β : ℝ) (hβ : 0 < β) :
    (4 * Real.pi * β) ^ (-(3 / 2 : ℝ)) = (lam β ^ 3)⁻¹ := by
  have hbase : 0 ≤ 4 * Real.pi * β := by positivity
  have hcube : lam β ^ 3 = (4 * Real.pi * β) ^ (3 / 2 : ℝ) := by
    rw [lam, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase]
    norm_num
  rw [hcube, Real.rpow_neg hbase]

/-- Heat density at time mβ, written using the wavelength at β. -/
theorem heat_scaling (m : ℕ) (L β : ℝ) (k : Z3)
    (hm : 1 ≤ m) (_hL : 0 < L) (hβ : 0 < β) :
    L ^ 3 * heat (m * β) (L ^ 2 * zsq k) =
      (L / lam β) ^ 3 * (m : ℝ) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(L ^ 2 * zsq k) / (4 * m * β)) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hbase : 0 ≤ 4 * Real.pi * β := by positivity
  rw [heat, show 4 * Real.pi * ((m : ℝ) * β) = (4 * Real.pi * β) * m by ring,
    Real.mul_rpow hbase hmpos.le, heat_prefactor β hβ, div_pow]
  rw [show 4 * ((m : ℝ) * β) = 4 * m * β by ring]
  ring

/-- The arithmetic–geometric mean bound in the proof of Theorem 4.5. -/
theorem amgm_exponent (m L β z : ℝ) (k : Z3) (hm : 0 < m) (hβ : 0 < β)
    (hz : z ∈ Set.Ioo 0 1) :
    Real.sqrt (Real.log (1 / z) / (2 * β)) * L * eucl k ≤
      m / 2 * Real.log (1 / z) + L ^ 2 * zsq k / (4 * m * β) := by
  have hlog : 0 ≤ Real.log (1 / z) := by
    rw [one_div, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hz.1.le hz.2.le)
  have hzsq : 0 ≤ zsq k := Finset.sum_nonneg (fun i _ => sq_nonneg (k i : ℝ))
  have hroot := Real.sq_sqrt (div_nonneg hlog (by positivity : 0 ≤ 2 * β))
  have hroot' : Real.sqrt (Real.log (1 / z) / (2 * β)) ^ 2 * (2 * β) =
      Real.log (1 / z) := (eq_div_iff (by positivity : (2 * β : ℝ) ≠ 0)).mp hroot
  have heucl : eucl k ^ 2 = zsq k := Real.sq_sqrt hzsq
  have hden : 0 < 4 * m * β := by positivity
  have hsq := sq_nonneg
    (2 * m * β * Real.sqrt (Real.log (1 / z) / (2 * β)) - L * eucl k)
  have hscaled :
      (Real.sqrt (Real.log (1 / z) / (2 * β)) * L * eucl k -
        m / 2 * Real.log (1 / z)) * (4 * m * β) ≤ L ^ 2 * zsq k := by
    nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg β),
      congrArg (fun x : ℝ => 2 * m ^ 2 * β * x) hroot',
      congrArg (fun x : ℝ => L ^ 2 * x) heucl]
  have hdiv := (le_div_iff₀ hden).mpr hscaled
  linarith

/-- Activity and the heat exponential separate into cycle and winding factors. -/
theorem activity_heat_le (m : ℕ) (L β z : ℝ) (k : Z3)
    (hm : 1 ≤ m) (_hL : 0 < L) (hβ : 0 < β) (hz : z ∈ Set.Ioo 0 1) :
    z ^ m * Real.exp (-(L ^ 2 * zsq k) / (4 * m * β)) ≤
      z ^ ((m : ℝ) / 2) *
        Real.exp (-(Real.sqrt (Real.log (1 / z) / (2 * β)) * L * eucl k)) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hamgm := amgm_exponent (m : ℝ) L β z k hmpos hβ hz
  rw [← Real.rpow_natCast z m, Real.rpow_def_of_pos hz.1,
    Real.rpow_def_of_pos hz.1, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [one_div, Real.log_inv] at hamgm ⊢
  simp only [neg_div] at hamgm ⊢
  nlinarith only [hamgm]

end HeatAmgm

/-- N7c proves both analytic steps of Theorem 4.5 without additional hypotheses. -/
theorem node_n7c : NodeN7cStatement :=
  ⟨HeatAmgm.heat_scaling, HeatAmgm.activity_heat_le⟩

end SFLean.Normal
