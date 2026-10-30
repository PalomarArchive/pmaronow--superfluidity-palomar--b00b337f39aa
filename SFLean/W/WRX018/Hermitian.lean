module

public import SFLean.Full.Response.MomentumNodes
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators

namespace SFLean.Full.W.WRX018
open SFLean.Full.Response

theorem FiniteGeneratorHermitianStatement_holds :
    SFLean.Full.Response.FiniteGeneratorHermitianStatement := by
  intro d ρ P hρ hP b
  apply Matrix.IsHermitian.ext
  intro i j
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (hP b k i).star.mul (hP b k j))
  have heq : (fun s : ℝ => ∑ k : Fin d,
      star (ρ (coordinateVector b s) k i) * ρ (coordinateVector b s) k j) =
      (fun _ : ℝ => (1 : Matrix (Fin d) (Fin d) ℂ) i j) := by
    funext s
    exact congrFun (congrFun (hρ.2.2.1 (coordinateVector b s)) i) j
  simp only [Pi.mul_apply] at hd
  rw [heq] at hd
  have hz := hd.unique (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin d) (Fin d) ℂ) i j))
  have hcoord : coordinateVector b 0 = 0 := by
    ext c
    simp [coordinateVector]
  simp [hcoord, hρ.1, Matrix.one_apply, mul_ite, ite_mul,
    Finset.sum_add_distrib] at hz
  apply mul_left_cancel₀ Complex.I_ne_zero
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg, starRingEnd_apply] using hz)

end SFLean.Full.W.WRX018
