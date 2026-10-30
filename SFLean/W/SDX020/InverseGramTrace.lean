module

public import SFLean.Full.Thermal.Sandwich.Gram
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace SFLean.Full.W.SDX020

theorem trace_mul_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hC, Matrix.star_eq_conjTranspose, ← Matrix.trace_mul_cycle C B C.conjTranspose]
  exact (RCLike.nonneg_iff.mp (hB.mul_mul_conjTranspose_same C).trace_nonneg).1

theorem InverseGramTraceStatement_holds :
    SFLean.Full.Thermal.Sandwich.InverseGramTraceStatement := by
  intro k G D Q hG hD
  have h := trace_mul_re_nonneg hG.inv.posSemidef hD
  simp [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul, Complex.mul_re] at h
  linarith

end SFLean.Full.W.SDX020
