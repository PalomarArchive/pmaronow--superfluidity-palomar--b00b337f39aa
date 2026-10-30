module

public import SFLean.Full.Thermal.Slab.Window
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
namespace SFLean.Full.W.WETA
open SFLean.Full.Thermal.Slab

theorem quadratic_le_linear (c a x : ℝ) (hc : 0 < c) :
    a*x-c*x^2 ≤ (a+1)^2/(4*c)-x := by
  have h : a*x-c*x^2+x ≤ (a+1)^2/(4*c) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*c)).2
    nlinarith [sq_nonneg (2*c*x-(a+1))]
  linarith

def polynomialEnvelope (n : ℕ) : ℝ := ((n:ℝ)+1)^4*Real.exp (-(n:ℝ))

theorem polynomialEnvelope_nonneg (n : ℕ) : 0 ≤ polynomialEnvelope n := by
  unfold polynomialEnvelope
  positivity

theorem polynomialEnvelope_summable : Summable polynomialEnvelope := by
  have h := (summable_nat_add_iff 1).2
    (Real.summable_pow_mul_exp_neg_nat_mul 4 (r := 1) zero_lt_one)
  apply (h.mul_left (Real.exp 1)).congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, neg_mul, one_mul]
  rw [mul_left_comm, ←Real.exp_add]
  congr 2
  ring

def exponentBudget (k : KernelConstants) (L : ℝ) : ℝ :=
  (k.C*L+2)^2/(4*k.c)+k.C*L+k.m0

def etaEnvelope (k : KernelConstants) (L : ℝ) (n : ℕ) : ℝ :=
  k.C*Real.exp (exponentBudget k L)*polynomialEnvelope n

theorem etaEnvelope_nonneg (k : KernelConstants) (L : ℝ) (hC : 0 ≤ k.C) (n : ℕ) :
    0 ≤ etaEnvelope k L n := by
  exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (polynomialEnvelope_nonneg n)

theorem etaEnvelope_summable (k : KernelConstants) (L : ℝ) :
    Summable (etaEnvelope k L) :=
  polynomialEnvelope_summable.mul_left _

theorem epsilon_pos (k : KernelConstants) (q : Parameters) (E : Event)
    (hk : kernelConstantsValid k) (ht : 0 < q.t) (hD : 0 < density q) :
    0 < epsilon k q E := by
  cases E with
  | all => norm_num [epsilon]
  | diameter => exact mul_pos hk.1 (Real.exp_pos _)
  | irregular => exact mul_pos (hk.2.2.2 q.t ht) (Real.rpow_pos_of_pos hD _)

theorem eta_nonneg (k : KernelConstants) (q : Parameters) (E : Event) (lam : ℝ)
    (n : ℕ) (hC : 0 ≤ k.C) (hlam : 0 ≤ lam) (heps : 0 ≤ epsilon k q E) :
    0 ≤ eta k q E lam n := by
  unfold eta
  rw [ell_formula k q E lam n hC]
  positivity

theorem eta_exponent_le (k : KernelConstants) (q : Parameters) (L lam : ℝ) (n : ℕ)
    (hC : 0 ≤ k.C) (hc : 0 < k.c) (ht : 0 < q.t) (ht1 : q.t ≤ 1)
    (hlam : lam ≤ L) :
    k.C*lam*((n:ℝ)+1) + (-k.c*(n:ℝ)^2/q.t) + (k.m0+n) ≤
      exponentBudget k L - n := by
  have htime : -k.c*(n:ℝ)^2/q.t ≤ -k.c*(n:ℝ)^2 := by
    apply (div_le_iff₀ ht).2
    have hn : 0 ≤ k.c*(n:ℝ)^2 := mul_nonneg hc.le (sq_nonneg _)
    nlinarith [mul_nonneg hn (sub_nonneg.mpr ht1)]
  have htilt : k.C*lam*((n:ℝ)+1) ≤ k.C*L*((n:ℝ)+1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam hC) (by positivity)
  have hsquare := quadratic_le_linear k.c (k.C*L+1) (n:ℝ) hc
  unfold exponentBudget
  rw [show k.C*L+1+1 = k.C*L+2 by ring] at hsquare
  nlinarith

theorem weighted_eta_le_envelope (k : KernelConstants) (q : Parameters) (E : Event)
    (L lam : ℝ) (n : ℕ) (hC : 0 ≤ k.C) (hc : 0 < k.c)
    (ht : 0 < q.t) (ht1 : q.t ≤ 1) (hlam0 : 0 ≤ lam) (hlam : lam ≤ L)
    (heps : 0 ≤ epsilon k q E) :
    ((n:ℝ)+1)^3*eta k q E lam n ≤
      etaEnvelope k L n * lam * epsilon k q E^(1/3:ℝ) := by
  unfold eta
  rw [ell_formula k q E lam n hC]
  calc
    _ = k.C*lam*epsilon k q E^(1/3:ℝ)*((n:ℝ)+1)^4 *
        Real.exp (k.C*lam*((n:ℝ)+1) + (-k.c*(n:ℝ)^2/q.t) + (k.m0+n)) := by
      simp only [Real.exp_add]
      ring
    _ ≤ k.C*lam*epsilon k q E^(1/3:ℝ)*((n:ℝ)+1)^4 *
        Real.exp (exponentBudget k L - n) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (eta_exponent_le k q L lam n hC hc ht ht1 hlam))
        (by positivity)
    _ = etaEnvelope k L n * lam * epsilon k q E^(1/3:ℝ) := by
      rw [sub_eq_add_neg, Real.exp_add]
      unfold etaEnvelope polynomialEnvelope
      ring

end SFLean.Full.W.WETA
