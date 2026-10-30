module

public import SFLean.Full.Response.MomentumNodes
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Commutation of finite matrix generators by differentiating the group law. -/

namespace SFLean.Full.W.WRX016

open SFLean.Full.Response
open scoped BigOperators

/-- Differentiating a curve of matrices in the centralizer of a fixed matrix. -/
theorem commute_of_entrywise_derivative {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {D B : Matrix (Fin d) (Fin d) ℂ} {x : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (D i j) x)
    (hcomm : ∀ t, Commute (A t) B) : Commute D B := by
  change D * B = B * D
  ext i j
  have hleft : HasDerivAt (fun t => (A t * B) i j) ((D * B) i j) x := by
    simpa only [Matrix.mul_apply] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hA i k).mul_const (B k j))
  have hright : HasDerivAt (fun t => (B * A t) i j) ((B * D) i j) x := by
    simpa only [Matrix.mul_apply] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hA k j).const_mul (B i k))
  have heq : (fun t => (A t * B) i j) = (fun t => (B * A t) i j) := by
    funext t
    exact congrArg (fun M => M i j) (hcomm t).eq
  rw [heq] at hleft
  exact hleft.unique hright

/-- The coordinate generators commute because the representation matrices commute. -/
theorem FiniteGeneratorCommuteStatement_holds :
    SFLean.Full.Response.FiniteGeneratorCommuteStatement := by
  intro d ρ P hρ hP b c
  have hrep : ∀ z w, Commute (ρ z) (ρ w) := by
    intro z w
    change ρ z * ρ w = ρ w * ρ z
    rw [← hρ.2.1 z w, ← hρ.2.1 w z, add_comm z w]
  have hgen : ∀ b z, Commute ((-Complex.I) • P b) (ρ z) := by
    intro b z
    exact commute_of_entrywise_derivative (fun i j => hP b i j)
      (fun t => hrep (coordinateVector b t) z)
  have hbc : Commute ((-Complex.I) • P c) ((-Complex.I) • P b) :=
    commute_of_entrywise_derivative (fun i j => hP c i j)
      (fun t => (hgen b (coordinateVector c t)).symm)
  have hI : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  exact ((Commute.smul_right_iff₀ hI).mp ((Commute.smul_left_iff₀ hI).mp hbc)).symm

end SFLean.Full.W.WRX016
