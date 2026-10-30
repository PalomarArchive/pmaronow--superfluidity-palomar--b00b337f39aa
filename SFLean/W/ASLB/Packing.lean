module

public import SFLean.Full.Contrib.ASLB.Leaves
public import SFLean.W.LTX013.Packing

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.ASLB
open SFLean.Full.Contrib
open SFLean.Full.Contrib.ASLB
open SFLean.Full.Challenge.V2.Stiffness
open Paths

theorem PackingStatement_holds : PackingStatement := by
  intro s hs
  have hα : 2 ≤ s.alpha0 := hs.1.1.1
  refine ⟨(4*s.alpha0+4)^2, by nlinarith, ?_⟩
  intro q hq
  have hD : 0 < SUPT.density q := SUPT.density_pos q hq.2.1
  let d := Real.sqrt (SUPT.density q)
  have hd : 0 < d := Real.sqrt_pos.2 hD
  have hd2 : d^2 = SUPT.density q := Real.sq_sqrt hD.le
  have hlarge : 4*s.alpha0+4 ≤ d := by
    have hfloor := hq.2.2.2.2.2.1
    nlinarith
  let n : ℕ := ⌈d⌉₊
  have hn : 0 < n := Nat.ceil_pos.2 hd
  have hdn : d ≤ (n : ℝ) := Nat.le_ceil d
  have hnlt : (n : ℝ) < d+1 := Nat.ceil_lt_add_one hd.le
  have hK : 0 < (q.K.val : ℝ) := by exact_mod_cast q.K.property
  have hN : (q.N : ℝ) = SUPT.density q * (q.K.val : ℝ)^3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hK.ne')).symm
  have hd3 : SUPT.density q ≤ d^3 := by nlinarith [sq_nonneg d]
  have hcard : q.N ≤ (q.K.val*n)^3 := by
    have hn3 := pow_le_pow_left₀ hd.le hdn 3
    have hprod := mul_le_mul_of_nonneg_right (hd3.trans hn3)
      (show 0 ≤ (q.K.val : ℝ)^3 by positivity)
    have hcardR : (q.N : ℝ) ≤ ((q.K.val*n : ℕ) : ℝ)^3 := by
      rw [hN, Nat.cast_mul, mul_pow]
      simpa only [mul_comm] using hprod
    exact_mod_cast hcardR
  have hapos : 0 < q.alpha := by linarith [hq.2.2.1]
  have hupper : q.alpha * (n : ℝ) < SUPT.density q := by
    have hp := mul_lt_mul_of_pos_left hnlt hapos
    have hαq := hq.2.2.2.1
    have hbound := mul_le_mul_of_nonneg_right hαq (show 0 ≤ d+1 by positivity)
    nlinarith [mul_nonneg (show 0 ≤ d-2*s.alpha0 by linarith)
      (show 0 ≤ d-1 by linarith)]
  have hgap : q.alpha / SUPT.density q <
      (SUPT.length q).val / (q.K.val*n : ℕ) := by
    apply (lt_div_iff₀ (Nat.cast_pos.2 (Nat.mul_pos q.K.property hn))).2
    change q.alpha / SUPT.density q * ((q.K.val*n : ℕ) : ℝ) < (q.K.val : ℝ)
    rw [Nat.cast_mul]
    have hsmall : q.alpha / SUPT.density q * (n : ℝ) < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hD]
      exact hupper
    nlinarith [mul_lt_mul_of_pos_left hsmall hK]
  exact LTX013.grid_allowed_nonempty q.N (SUPT.length q) (q.alpha/SUPT.density q)
    (q.K.val*n) (Nat.mul_pos q.K.property hn) hcard hgap

end SFLean.Full.W.ASLB
