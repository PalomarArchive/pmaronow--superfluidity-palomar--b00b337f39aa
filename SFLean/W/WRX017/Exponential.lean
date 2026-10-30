module

public import SFLean.Full.Response.MomentumNodes
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

open scoped BigOperators Matrix.Norms.Operator

namespace SFLean.Full.W.WRX017

open SFLean.Full.Response SFLean.Full.Operators

theorem oneParameter_derivative {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (f : ℝ → A) (v : A) (hadd : ∀ s t, f (s + t) = f s * f t)
    (hderiv : HasDerivAt f v 0) (s : ℝ) : HasDerivAt f (v * f s) s := by
  have h := hderiv.mul_const (f s)
  have hshift : HasDerivAt (fun t => f (t - s) * f s) (v * f s) s := by
    have h' : HasDerivAt (fun t => f t * f s) (v * f s) (s - s) := by
      simpa only [sub_self] using h
    exact h'.comp_sub_const s s
  convert hshift using 1
  funext t
  rw [← hadd, sub_add_cancel]

theorem oneParameter_eq_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (f : ℝ → A) (v : A) (hzero : f 0 = 1)
    (hadd : ∀ s t, f (s + t) = f s * f t) (hderiv : HasDerivAt f v 0) (s : ℝ) :
    f s = NormedSpace.exp (s • v) := by
  have hd := oneParameter_derivative f v hadd hderiv
  have hprod (t : ℝ) :
      HasDerivAt (fun r : ℝ => NormedSpace.exp (r • (-v)) * f r) 0 t := by
    convert (hasDerivAt_exp_smul_const (-v) t).mul (hd t) using 1
    simp only [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hprod t).differentiableAt) (fun t => (hprod t).deriv) s 0
  have hproduct : NormedSpace.exp (s • (-v)) * f s = 1 := by
    simpa only [zero_smul, NormedSpace.exp_zero, hzero, one_mul] using hconst
  have hinverse : NormedSpace.exp (s • v) * NormedSpace.exp (s • (-v)) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (Commute.refl (s • v)).neg_right]
    · simp only [add_neg_cancel, NormedSpace.exp_zero]
    all_goals simp [NormedSpace.expSeries_radius_eq_top]
  calc
    f s = (NormedSpace.exp (s • v) * NormedSpace.exp (s • (-v))) * f s := by
      rw [hinverse, one_mul]
    _ = NormedSpace.exp (s • v) * (NormedSpace.exp (s • (-v)) * f s) := mul_assoc _ _ _
    _ = NormedSpace.exp (s • v) := by rw [hproduct, mul_one]

theorem coordinateVector_zero (b : Fin 3) : coordinateVector b 0 = 0 := by
  ext c
  simp [coordinateVector]

theorem coordinateVector_add (b : Fin 3) (s t : ℝ) :
    coordinateVector b (s + t) = coordinateVector b s + coordinateVector b t := by
  ext c
  by_cases hc : c = b <;> simp [coordinateVector, hc]

theorem coordinateRepresentation_eq_exp (d : ℕ)
    (ρ : R3 → Matrix (Fin d) (Fin d) ℂ)
    (P : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsMatrixRepresentation d ρ) (hP : MatrixGenerator d ρ P)
    (b : Fin 3) (s : ℝ) :
    ρ (coordinateVector b s) = NormedSpace.exp ((s : ℂ) • (-Complex.I • P b)) := by
  have hd : HasDerivAt (fun t : ℝ => ρ (coordinateVector b t)) (-Complex.I • P b) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    exact hP b i j
  have he := oneParameter_eq_exp (fun t => ρ (coordinateVector b t))
    (-Complex.I • P b) (by rw [coordinateVector_zero, hρ.1])
    (fun t r => by rw [coordinateVector_add, hρ.2.1]) hd s
  convert! he using 2

theorem sum_coordinateVector (z : R3) : (∑ b : Fin 3, coordinateVector b (z b)) = z := by
  ext c
  simp [coordinateVector, WithLp.ofLp_sum, Finset.sum_apply]

theorem representation_sum_eq_exp (d : ℕ)
    (ρ : R3 → Matrix (Fin d) (Fin d) ℂ)
    (P : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsMatrixRepresentation d ρ) (hP : MatrixGenerator d ρ P)
    (hcomm : ∀ b c, Commute (P b) (P c)) (z : R3) (s : Finset (Fin 3)) :
    ρ (∑ b ∈ s, coordinateVector b (z b)) =
      NormedSpace.exp (∑ b ∈ s, (z b : ℂ) • (-Complex.I • P b)) := by
  induction s using Finset.induction_on with
  | empty => simp [hρ.1]
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, hρ.2.1,
      coordinateRepresentation_eq_exp d ρ P hρ hP, ih]
    symm
    apply Matrix.exp_add_of_commute
    apply Commute.sum_right
    intro c hc
    exact (((hcomm b c).smul_left (-Complex.I)).smul_left (z b : ℂ)).smul_right
      (-Complex.I) |>.smul_right (z c : ℂ)

theorem FiniteGeneratorExponentialStatement_holds :
    SFLean.Full.Response.FiniteGeneratorExponentialStatement := by
  intro d ρ P hρ hP hcomm z
  have h := representation_sum_eq_exp d ρ P hρ hP hcomm z Finset.univ
  rw [sum_coordinateVector] at h
  convert! h using 2
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  exact smul_comm (-Complex.I) (z b : ℂ) (P b)

end SFLean.Full.W.WRX017
