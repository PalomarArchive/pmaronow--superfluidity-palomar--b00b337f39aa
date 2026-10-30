module

public import SFLean.W.ENW013.ZeroWeights

@[expose] public section

namespace SFLean.Full.W.ENW013
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix SFLean.Full.Entropy

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem regularized_posDef (M : Matrix d d ℂ) (hM : M.PosSemidef) (n : ℕ) :
    (regularizedMatrix M n).PosDef := by
  have ht : 0 < (1 : ℝ) / (n + 1) := by positivity
  have hc : 0 < (1 + (Fintype.card d : ℝ) / (n + 1))⁻¹ := by positivity
  exact (Matrix.PosDef.posSemidef_add hM (Matrix.PosDef.one.smul ht)).smul hc

theorem regularized_trace (M : Matrix d d ℂ) (hM : M.trace.re = 1) (n : ℕ) :
    (regularizedMatrix M n).trace.re = 1 := by
  have hs (r : ℝ) (A : Matrix d d ℂ) : (r • A).trace.re = r * A.trace.re := by
    simp [Matrix.trace_smul, Complex.mul_re]
  have hc : 1 + (Fintype.card d : ℝ) / (n + 1) ≠ 0 := ne_of_gt (by positivity)
  rw [regularizedMatrix, hs, Matrix.trace_add, Complex.add_re, hM, hs]
  simp only [Matrix.trace_one, Complex.natCast_re]
  convert inv_mul_cancel₀ hc using 1 <;> ring

theorem mixture_posSemidef {k : ℕ} (T : Fin k → Matrix d d ℂ)
    (hT : ∀ i, (T i).PosSemidef) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (matrixMixture p T).PosSemidef := by
  exact Matrix.posSemidef_sum _ (fun i _ => (hT i).smul (hp i))

theorem regularized_mixture {k : ℕ} (T : Fin k → Matrix d d ℂ)
    (p : Fin k → ℝ) (hp : ProbabilityWeights p) (n : ℕ) :
    regularizedMatrix (matrixMixture p T) n =
      matrixMixture p (fun i => regularizedMatrix (T i) n) := by
  let c : ℝ := (1 + (Fintype.card d : ℝ) / (n + 1))⁻¹
  let t : ℝ := 1 / (n + 1)
  have hs : ∑ i, p i • (t • (1 : Matrix d d ℂ)) = t • 1 := by
    rw [← Finset.sum_smul, hp.2, one_smul]
  change c • ((∑ i, p i • T i) + t • 1) = ∑ i, p i • (c • (T i + t • 1))
  calc
    _ = c • (∑ i, p i • (T i + t • 1)) := by
      simp only [smul_add, Finset.sum_add_distrib, hs]
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact smul_comm c (p i) _

theorem RegularizedMixtureStatement_holds (d : Type*) [Fintype d] [DecidableEq d] :
    SFLean.Full.Entropy.RegularizedMixtureStatement d := by
  intro k T hT p q hpq n
  cases k with
  | zero =>
      have h := hpq.1.2
      simp at h
  | succ k =>
      let R : Fin (k + 1) → Matrix d d ℂ := fun i => regularizedMatrix (T i) n
      have hR : ∀ i, (R i).PosDef ∧ (R i).trace.re = 1 := fun i =>
        ⟨regularized_posDef (T i) (hT i).1 n, regularized_trace (T i) (hT i).2 n⟩
      have hpos (w : Fin (k + 1) → ℝ) (hw : ProbabilityWeights w) :
          (∑ i, w i • R i).PosDef := by
        change (matrixMixture w (fun i => regularizedMatrix (T i) n)).PosDef
        rw [← regularized_mixture T w hw n]
        exact regularized_posDef _ (mixture_posSemidef T (fun i => (hT i).1) w hw.1) n
      have hbound := compatible_mixture_dpi R hR p q hpq.1.1 hpq.2.1.1 hpq.2.2
        (hpos p hpq.1) (hpos q hpq.2.1)
      unfold regularizedRelative
      rw [regularized_mixture T p hpq.1 n, regularized_mixture T q hpq.2.1 n]
      exact (ENNReal.ofReal_le_ofReal hbound).trans (classical_log_sum_bound p q hpq)

end
end SFLean.Full.W.ENW013
