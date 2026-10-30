module

public import SFLean.W.AMM15.Heat
public import SFLean.W.AMM15.Support

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM15
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem epsilon_nonneg (k : KernelConstants) (hk : kernelConstantsValid k)
    (q : Parameters) (hq : basicRanges q) (E : Event) : 0 ≤ epsilon k q E := by
  have ht : 0 < q.t := hq.2.2.2.2.2.2.1
  have hd : 0 < density q := lt_trans (by norm_num) hq.2.2.2.1
  cases E <;> simp only [epsilon]
  · norm_num
  · exact mul_nonneg hk.1.le (Real.exp_pos _).le
  · exact mul_nonneg (hk.2.2.2 q.t ht).le (Real.rpow_nonneg hd.le _)

theorem epsilon_mono (a b : KernelConstants) (ha : kernelConstantsValid a)
    (q : Parameters) (hq : basicRanges q) (E : Event)
    (hC : a.C ≤ b.C) (hc : b.c ≤ a.c)
    (hr : a.Cirregular q.t ≤ b.Cirregular q.t) :
    epsilon a q E ≤ epsilon b q E := by
  have ht : 0 < q.t := hq.2.2.2.2.2.2.1
  have hd : 0 < density q := lt_trans (by norm_num) hq.2.2.2.1
  cases E <;> simp only [epsilon]
  · rfl
  · apply mul_le_mul hC _ (Real.exp_pos _).le (ha.1.le.trans hC)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg hc) ht.le
  · exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hd.le _)

theorem cube_coefficient (D C : ℝ) (hD : 0 ≤ D) (hC : (D+1)^2 ≤ C) :
    D ≤ (Real.sqrt C)^3 := by
  have hC0 : 0 ≤ C := (sq_nonneg _).trans hC
  have hs : D+1 ≤ Real.sqrt C := (Real.le_sqrt (by positivity) hC0).mpr hC
  have hone : 1 ≤ Real.sqrt C := by linarith
  calc
    D ≤ Real.sqrt C := by linarith
    _ ≤ (Real.sqrt C)^3 := le_self_pow₀ hone (by norm_num)

theorem interpolate_cubes (X G W V : ℝ≥0∞) (r A B H T e f : ℝ)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hT : 0 ≤ T) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hXG : X ≤ G) (hXA : X ≤ ENNReal.ofReal (A*r*e))
    (hXB : X ≤ ENNReal.ofReal (B*r*f))
    (hheat : ENNReal.ofReal (r^2)*G ≤ ENNReal.ofReal H*W^3)
    (htube : W ≤ ENNReal.ofReal T*V) :
    X^3 ≤ ENNReal.ofReal (A*B*H*T^3*e*f)*V^3 := by
  calc
    X^3 ≤ G * ENNReal.ofReal (A*r*e) * ENNReal.ofReal (B*r*f) := by
      simpa only [pow_succ, pow_one, pow_zero, one_mul] using
        mul_le_mul (mul_le_mul hXG hXA zero_le zero_le) hXB zero_le zero_le
    _ = ENNReal.ofReal (A*B*e*f) * (ENNReal.ofReal (r^2)*G) := by
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow] <;> ring
    _ ≤ ENNReal.ofReal (A*B*e*f) * (ENNReal.ofReal H*W^3) :=
      mul_le_mul_right hheat _
    _ ≤ ENNReal.ofReal (A*B*e*f) *
        (ENNReal.ofReal H*(ENNReal.ofReal T*V)^3) := by gcongr
    _ = _ := by
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, mul_pow]
      <;> ring

theorem rareFactor_cube (k : KernelConstants) (q : Parameters) (E : Event) (n : ℕ)
    (he : 0 ≤ epsilon k q E) :
    (rareFactor k q E n)^3 = (Real.sqrt k.C)^3 *
      Real.exp (3*(-k.c*(n:ℝ)^2/q.t)) * epsilon k q E := by
  unfold rareFactor
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  have hp : (epsilon k q E ^ (1/3 : ℝ))^3 = epsilon k q E := by
    convert Real.rpow_inv_natCast_pow he (by norm_num : (3:ℕ) ≠ 0) using 1 <;> norm_num
  rw [hp]
  norm_num

end SFLean.Full.W.AMM15
