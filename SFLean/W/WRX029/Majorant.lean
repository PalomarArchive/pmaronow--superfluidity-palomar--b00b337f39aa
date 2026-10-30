module

public import SFLean.Full.Response.TraceNodes
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.WRX029
open SFLean.Full.Response SFLean.Full.Operators SFLean.Full.Defs

theorem small_power_bound (x A e : ℝ) (hA : 0 ≤ A)
    (he : 0 ≤ e) (hsq : x ^ 2 = A * e) (j : ℕ) (hj : j ≤ 2) :
    x ^ j ≤ (1 + A) * (1 + e) := by
  have h : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  interval_cases j <;> norm_num <;> nlinarith

theorem HeatDerivativeMajorantStatement_holds :
    SFLean.Full.Response.HeatDerivativeMajorantStatement := by
  intro hgroup hheat N hN L a ha hne B hB β hderiv
  refine ⟨hderiv.1, ?_⟩
  intro r hr
  let A : ℝ := (2 * β.val / L.val) ^ 2 * N
  let c : ℝ := 2 * β.val * N * r ^ 2 / L.val ^ 2
  let C : ℝ := Real.exp c * (1 + A)
  refine ⟨fun k => C * ((B.size k : ℝ) * (1 + B.energy k) ^ 1 *
    Real.exp (-(β.val / 2) * B.energy k)),
    (hgroup hheat N hN L a ha hne B hB 1 (β.val / 2)
      (half_pos β.property)).mul_left C, ?_⟩
  intro j hj x hx k
  have he : 0 ≤ B.energy k := (hB.2.1 k).1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsqrt : (Real.sqrt ((N : ℝ) * B.energy k)) ^ 2 =
      (N : ℝ) * B.energy k := Real.sq_sqrt (by positivity)
  have hpow := small_power_bound
    (2 * β.val * Real.sqrt ((N : ℝ) * B.energy k) / L.val) A (B.energy k)
    hA he
    (by dsimp [A]; simp only [div_pow, mul_pow, hsqrt]; ring) j hj
  have h := hderiv.2 k j hj r hr x hx
  apply h.trans
  calc
    _ ≤ Real.exp (-β.val * B.energy k) * (B.size k : ℝ) *
        ((1 + A) * (1 + B.energy k)) *
          Real.exp (β.val * B.energy k / 2 + c) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = C * ((B.size k : ℝ) * (1 + B.energy k) ^ 1 *
        Real.exp (-(β.val / 2) * B.energy k)) := by
      have hexp : Real.exp (-β.val * B.energy k) *
          Real.exp (β.val * B.energy k / 2 + c) =
          Real.exp c * Real.exp (-(β.val / 2) * B.energy k) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      dsimp [C]
      simp only [pow_one]
      calc
        _ = ((B.size k : ℝ) * ((1 + A) * (1 + B.energy k))) *
            (Real.exp (-β.val * B.energy k) *
              Real.exp (β.val * B.energy k / 2 + c)) := by ring
        _ = _ := by rw [hexp]; ring

end SFLean.Full.W.WRX029
