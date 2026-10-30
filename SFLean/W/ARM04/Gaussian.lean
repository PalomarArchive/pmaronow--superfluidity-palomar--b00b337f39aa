module

public import SFLean.W.OPW035.GaussianLatticeHeat
public import SFLean.Full.Thermal.Energy.Geometry
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SumIntegralComparisons

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.ARM04

theorem integer_gaussian_le {a : ℝ} (ha : 0 < a) :
    (∑' z : ℤ, Real.exp (-a * (z : ℝ)^2)) ≤ 1 + Real.sqrt (Real.pi/a) := by
  have hanti : AntitoneOn (fun x : ℝ => Real.exp (-a*x^2)) (Ici 0) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (neg_nonpos.mpr ha.le)
  have hb := hanti.tsum_add_one_le_integral
    (integrable_exp_neg_mul_sq ha).integrableOn (fun _ _ => Real.exp_nonneg _)
  rw [integral_gaussian_Ioi] at hb
  have hs := SFLean.Full.W.OPW035.summable_nat_gaussian ha
  have hs' := (summable_nat_add_iff 1).mpr hs
  have hn : (∑' n : ℕ, Real.exp (-a * ((-(n+1) : ℤ) : ℝ)^2)) =
      ∑' n : ℕ, Real.exp (-a * ((n : ℝ)+1)^2) := by
    apply tsum_congr
    intro n
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_sq]
  rw [tsum_of_nat_of_neg_add_one (f := fun z : ℤ => Real.exp (-a*(z : ℝ)^2))
    (by simpa using hs) (by simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      neg_sq, Nat.cast_add, Nat.cast_one] using hs'), hn]
  simp only [Int.cast_natCast]
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero]
  simp only [Nat.cast_add, Nat.cast_one] at hb ⊢
  linarith

theorem periodic_gaussian_le (L : OAI.HardSphere.Length) {T : ℝ} (hT : 0 < T) :
    (∑' z : ℤ, ENNReal.ofReal (Real.exp (-(T⁻¹ * (2*Real.pi/L.val)^2) *
      (z : ℝ)^2))) ≤ ENNReal.ofReal (1 + L.val * Real.sqrt T) := by
  have hL := L.property
  let a : ℝ := T⁻¹ * (2*Real.pi/L.val)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hs := SFLean.Full.W.OPW035.summable_int_gaussian ha
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) hs]
  apply ENNReal.ofReal_le_ofReal
  apply (integer_gaussian_le ha).trans
  refine add_le_add le_rfl ?_
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ ha).mpr
  have heq : (L.val * Real.sqrt T)^2 * a = 4*Real.pi^2 := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt hT.le]
    field_simp; ring
  rw [heq]
  nlinarith [Real.pi_gt_three]

theorem gaussian_cube_le (L : OAI.HardSphere.Length) {T : ℝ} (hT : 0 < T) :
    (1 + L.val * Real.sqrt T)^3 ≤
      4*(1 + L.val^3 * Real.rpow T (3/2 : ℝ)) := by
  have hx : 0 ≤ L.val * Real.sqrt T := mul_nonneg L.property.le (Real.sqrt_nonneg _)
  have hc : (1 + L.val * Real.sqrt T)^3 ≤ 4*(1 + (L.val * Real.sqrt T)^3) := by
    nlinarith [mul_nonneg (sq_nonneg (L.val * Real.sqrt T - 1)) (by linarith :
      0 ≤ L.val * Real.sqrt T + 1)]
  have hp : (Real.sqrt T)^3 = Real.rpow T (3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hT.le]
    norm_num
  simpa only [mul_pow, hp] using hc

theorem free_periodic_heat_le (j : ℕ) (L : OAI.HardSphere.Length)
    {T : ℝ} (hT : 0 < T) :
    SFLean.Full.Operators.freeTorusHeat j L T⁻¹ ≤
      ENNReal.ofReal (4*(1 + L.val^3 * Real.rpow T (3/2 : ℝ)))^j := by
  have hL := L.property
  let A := ∑' z : ℤ, ENNReal.ofReal
    (Real.exp (-(T⁻¹ * (2*Real.pi/L.val)^2) * (z : ℝ)^2))
  have hf : SFLean.Full.Operators.freeTorusHeat j L T⁻¹ ≤ (A^3)^j := by
    unfold SFLean.Full.Operators.freeTorusHeat SFLean.Full.Operators.freeTorusEnergy
    have he (k : SFLean.Full.Operators.Direction j → ℤ) :
        -T⁻¹ * ((2*Real.pi/L.val)^2 * ∑ p, (k p : ℝ)^2) =
          -(T⁻¹ * (2*Real.pi/L.val)^2) * ∑ p, (k p : ℝ)^2 := by ring
    simp_rw [he, SFLean.Full.W.OPW035.ofReal_exp_neg_mul_sum]
    convert SFLean.Full.W.OPW035.tsum_pi_prod_le (fun _ :
      SFLean.Full.Operators.Direction j => fun z : ℤ => ENNReal.ofReal
        (Real.exp (-(T⁻¹ * (2*Real.pi/L.val)^2) * (z : ℝ)^2))) using 1
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      ← pow_mul, mul_comm]
    simp only [A, mul_comm]
  refine hf.trans ?_
  apply pow_le_pow_left'
  calc
    A^3 ≤ (ENNReal.ofReal (1 + L.val * Real.sqrt T))^3 :=
      pow_le_pow_left' (periodic_gaussian_le L hT) 3
    _ = ENNReal.ofReal ((1 + L.val * Real.sqrt T)^3) :=
      (ENNReal.ofReal_pow (by positivity) 3).symm
    _ ≤ ENNReal.ofReal (4*(1 + L.val^3 * Real.rpow T (3/2 : ℝ))) :=
      ENNReal.ofReal_le_ofReal (gaussian_cube_le L hT)

end SFLean.Full.W.ARM04
