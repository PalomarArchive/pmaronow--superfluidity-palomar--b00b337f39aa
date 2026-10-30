module

public import SFLean.Full.Magnetic.ResponseNodes
public import SFLean.W.MGX091.LoopMarginal

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.MGX091
open SFLean.Full.Defs SFLean.Full.Magnetic

attribute [local irreducible] Paths.euclideanBridge

theorem killed_ne_top (N : ℕ) (L : Paths.Length) (a : ℝ) (Ω : Set R3)
    (β : Paths.Duration) (X Y : Paths.Start N) : killed N L a Ω β X Y ≠ ⊤ := by
  letI := SFLean.Full.W.PATH012.euclideanBridge_finite N β X Y
  exact measure_ne_top _ _

theorem diagonalWeight_ne_top (N : ℕ) (L : Paths.Length) (a : ℝ) (Ω : Set R3)
    (β : Paths.Duration) (X : Paths.Start N) : diagonalWeight N L a Ω β X ≠ ⊤ := by
  apply ENNReal.mul_ne_top
  · apply ENNReal.inv_ne_top.mpr
    exact_mod_cast Nat.factorial_ne_zero N
  · exact ENNReal.sum_ne_top.mpr (fun π _ => killed_ne_top N L a Ω β X _)

theorem kernel_zero (g : Gas) (hg : ValidGas g) (β : Paths.Duration) (X Y : Paths.Start g.N) :
    containerKernel g 0 0 false β X Y =
      ((killed g.N g.L g.exclusion g.shape β X Y).toReal : ℂ) := by
  classical
  have hB := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
    g.N g.L g.exclusion g.shape hg.2.2.1).2.measurableSet
  unfold containerKernel
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, neg_zero, Bool.false_eq_true,
    if_false, integral_zero, sub_zero, Complex.exp_zero]
  rw [integral_indicator_const (1 : ℂ) hB]
  simp only [measureReal_def, Complex.real_smul, mul_one, killed]

theorem diagonal_real (g : Gas) (hg : ValidGas g) (β : Paths.Duration) (X : Paths.Start g.N) :
    (diagonalWeight g.N g.L g.exclusion g.shape β X).toReal =
      (containerSymKernel g 0 0 false β X X).re := by
  classical
  have hd : (diagonalWeight g.N g.L g.exclusion g.shape β X).toReal =
      (g.N.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin g.N),
        (killed g.N g.L g.exclusion g.shape β X (fun i => X (π i))).toReal := by
    simp only [diagonalWeight, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    congr 1
    exact ENNReal.toReal_sum (fun π _ => killed_ne_top g.N g.L g.exclusion g.shape β X _)
  rw [hd]
  simp only [containerSymKernel, kernel_zero g hg]
  have he : (g.N.factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin g.N),
        ((killed g.N g.L g.exclusion g.shape β X (fun i => X (π i))).toReal : ℂ) =
      (((g.N.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin g.N),
        (killed g.N g.L g.exclusion g.shape β X (fun i => X (π i))).toReal : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [he, Complex.ofReal_re]

end SFLean.Full.W.MGX091
