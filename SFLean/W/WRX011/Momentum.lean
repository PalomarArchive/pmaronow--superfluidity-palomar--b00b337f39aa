module

public import SFLean.Full.Response.DerivativeNodes
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Tactic.IntervalCases

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.WRX011
open SFLean.Full.Response SFLean.Full.Operators SFLean.Full.Defs

theorem blockScalar_sum {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (k : ℕ) (c : Fin (B.size k) → ℂ) :
    blockScalar B k c = ∑ i, c i • scalar (B.vector k i) := by
  simp [blockScalar, blockJet, scalar]

theorem blockOrthonormal {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (hB : SpectralBlocks B) (k : ℕ) :
    Orthonormal ℂ (fun i => scalar (B.vector k i)) := by
  exact hB.2.2.2.1.comp (fun i => ⟨k, i⟩) (by
    intro i j hij
    exact eq_of_heq (Sigma.mk.inj hij).2)

theorem blockScalar_norm_sq {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (hB : SpectralBlocks B) (k : ℕ) (c : Fin (B.size k) → ℂ) :
    ‖blockScalar B k c‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [blockScalar_sum, @norm_sq_eq_re_inner ℂ]
  have h := (blockOrthonormal B hB k).inner_sum c c Finset.univ
  rw [h, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (star (c i) * c i).re = ‖c i‖ ^ 2
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem momentum_column_bound {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (hB : SpectralBlocks B) (hE : MomentumEnergyBound B) (k : ℕ)
    (b : Fin 3) (i : Fin (B.size k)) :
    (∑ l, ‖B.momentum k b l i‖ ^ 2) ≤ (N : ℝ) * B.energy k := by
  classical
  have h := hE k (Pi.single i 1)
  have hcoord : ‖blockScalar B k ((B.momentum k b).mulVec (Pi.single i 1))‖ ^ 2 ≤
      ∑ q : Fin 3, ‖blockScalar B k ((B.momentum k q).mulVec (Pi.single i 1))‖ ^ 2 :=
    Finset.single_le_sum (fun q _ =>
      sq_nonneg ‖blockScalar B k ((B.momentum k q).mulVec (Pi.single i 1))‖)
      (Finset.mem_univ b)
  have heq : (B.momentum k b).mulVec (Pi.single i 1) = fun l => B.momentum k b l i := by
    ext l
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [blockScalar_norm_sq B hB, heq] at hcoord
  have hnorm : ‖blockScalar B k (Pi.single i 1)‖ ^ 2 = 1 := by
    rw [blockScalar_norm_sq B hB]
    simp_rw [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]
    simp
  rw [hnorm, mul_one] at h
  exact hcoord.trans h

theorem hermitian_trace_sq {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hP : P.IsHermitian) :
    (Matrix.trace (P ^ 2)).re = ∑ i, ∑ l, ‖P l i‖ ^ 2 := by
  have heq : P ^ 2 = P.conjTranspose * P := by rw [hP, pow_two]
  rw [heq, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem finite_momentum_trace_bound {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hP : P.IsHermitian) (C : ℝ) (hC : 0 ≤ C)
    (hcol : ∀ i, (∑ l, ‖P l i‖ ^ 2) ≤ C) (j : ℕ) (hj : j ≤ 2) :
    |(Matrix.trace (P ^ j)).re| ≤ (d : ℝ) * (1 + C) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  interval_cases j
  · simp only [pow_zero, Matrix.trace_one, Complex.natCast_re, Fintype.card_fin,
      abs_of_nonneg hd]
    nlinarith
  · simp only [pow_one, Matrix.trace, Matrix.diag, Complex.re_sum]
    calc
      |∑ i, (P i i).re| ≤ ∑ i, |(P i i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, (1 + C) := by
        apply Finset.sum_le_sum
        intro i _
        have hs : ‖P i i‖ ^ 2 ≤ C :=
          (Finset.single_le_sum (fun l _ => sq_nonneg ‖P l i‖)
            (Finset.mem_univ i)).trans (hcol i)
        have hn : ‖P i i‖ ≤ 1 + C := by nlinarith [sq_nonneg (‖P i i‖ - 1)]
        exact (Complex.abs_re_le_norm _).trans hn
      _ = (d : ℝ) * (1 + C) := by simp [mul_add]
  · rw [hermitian_trace_sq P hP, abs_of_nonneg (by positivity)]
    calc
      (∑ i, ∑ l, ‖P l i‖ ^ 2) ≤ ∑ _ : Fin d, C :=
        Finset.sum_le_sum (fun i _ => hcol i)
      _ ≤ (d : ℝ) * (1 + C) := by simp; nlinarith

theorem MomentumTraceSummabilityStatement_holds : MomentumTraceSummabilityStatement := by
  intro hweight hheat N hN L a T ha hne B hB hH hE j hj
  have hsum := hweight hheat N hN L a ha hne B hB 1 T.val⁻¹
    (inv_pos.mpr T.property)
  apply (hsum.mul_left ((N : ℝ) + 1)).of_norm_bounded
  intro k
  have henergy : 0 ≤ B.energy k := (hB.2.1 k).1
  have hC : 0 ≤ (N : ℝ) * B.energy k := mul_nonneg (Nat.cast_nonneg N) henergy
  have htr := finite_momentum_trace_bound (B.momentum k 0) (hH.1 k 0)
    ((N : ℝ) * B.energy k) hC (momentum_column_bound B hB hE k 0) j hj
  rw [momentumTerm, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-(inverseTemperature T).val * B.energy k) *
        |(Matrix.trace (B.momentum k 0 ^ j)).re| ≤
      Real.exp (-(inverseTemperature T).val * B.energy k) *
        ((B.size k : ℝ) * (1 + N * B.energy k)) :=
      mul_le_mul_of_nonneg_left htr (Real.exp_pos _).le
    _ ≤ ((N : ℝ) + 1) *
        ((B.size k : ℝ) * (1 + B.energy k) ^ 1 * Real.exp (-T.val⁻¹ * B.energy k)) := by
      dsimp [inverseTemperature]
      have hc : 1 + (N : ℝ) * B.energy k ≤ ((N : ℝ) + 1) * (1 + B.energy k) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      nlinarith [mul_nonneg (Nat.cast_nonneg (B.size k))
        (mul_nonneg (Real.exp_pos (-T.val⁻¹ * B.energy k)).le
          (sub_nonneg.mpr hc))]

end SFLean.Full.W.WRX011
