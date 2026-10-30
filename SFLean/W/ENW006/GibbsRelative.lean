module

public import SFLean.Full.Entropy.GibbsRelative

@[expose] public section

/-! Spectral Gibbs relative entropy, including zero trial eigenvalues. -/

namespace SFLean.Full.W.ENW006
noncomputable section

open SFLean.Full.Entropy
open SFLean.Full.Entropy.Vendor.QuantumTrace
open scoped BigOperators ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J : Type*}

theorem scalarRelative_eq_of_pos {p q : ℝ} (_hp : 0 ≤ p) (hq : 0 < q) :
    scalarRelative p q =
      ENNReal.ofReal (q - p + p * (-Real.log q) - Real.negMulLog p) := by
  by_cases hz : p = 0
  · simp [scalarRelative, hz]
  · rw [scalarRelative, ite_eq_right hz, ite_eq_right hq.ne', Real.log_div hz hq.ne']
    congr 1
    rw [Real.negMulLog]
    ring

theorem scalar_relative_cost_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ q - p + p * (-Real.log q) - Real.negMulLog p :=
  sub_nonneg.mpr (negMulLog_le_crossEntropy hp hq)

omit [CompleteSpace E] in
theorem diagonal_of_eigenvectors (b : HilbertBasis I ℂ E) (T : E →L[ℂ] E)
    (p : I → ℝ) (he : ∀ i, T (b i) = (p i : ℂ) • b i) (i : I) :
    diagonal b T i = p i := by
  rw [diagonal, he, inner_smul_right, inner_self_eq_norm_sq_to_K,
    b.orthonormal.norm_eq_one]
  simp

theorem eigenvalues_hasSum (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ E)
    {T : E →L[ℂ] E} (hT : Density a T) (p : J → ℝ)
    (he : ∀ j, T (b j) = (p j : ℂ) • b j) : HasSum p 1 := by
  have h : HasSum (diagonal b T) 1 := hasSum_trace_basis a b hT.1 hT.2
  have heq : diagonal b T = p := funext (diagonal_of_eigenvectors b T p he)
  rwa [heq] at h

omit [CompleteSpace E] in
theorem relativeEntropy_eq_crossEntropy_sub_entropy
    (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E)
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 < q j)
    (hp1 : HasSum p 1) (hq1 : HasSum q 1) {H C : ℝ}
    (hH : HasSum (fun i => Real.negMulLog (p i)) H)
    (hC : HasSum (fun j => StochasticOverlap.diagonal (basisOverlap b c) p j *
      (-Real.log (q j))) C) :
    relativeEntropy b p c q = ENNReal.ofReal (C - H) := by
  let w := basisOverlap b c
  have hw : IsStochasticOverlap w := basisOverlap_stochastic b c
  let d (ij : I × J) := w ij.1 ij.2 *
    (q ij.2 - p ij.1 + p ij.1 * (-Real.log (q ij.2)) - Real.negMulLog (p ij.1))
  have hd : ∀ ij, 0 ≤ d ij := fun ij =>
    mul_nonneg (hw.1 _ _) (scalar_relative_cost_nonneg (hp _) (hq _))
  have hsum : HasSum d (C - H) := by
    have h := (((StochasticOverlap.hasSum_col_product w hw q hq1).sub
      (StochasticOverlap.hasSum_row_product w hw p hp1)).add
      (StochasticOverlap.hasSum_crossEntropy w hw hp hp1 hq hq1 hC)).sub
      (StochasticOverlap.hasSum_row_product w hw (fun i => Real.negMulLog (p i)) hH)
    convert h using 1
    · funext ij
      dsimp only [d]
      ring
    · ring
  calc
    relativeEntropy b p c q = ∑' ij : I × J, ENNReal.ofReal (d ij) := by
      apply tsum_congr
      intro ij
      rw [scalarRelative_eq_of_pos (hp _) (hq _)]
      change ENNReal.ofReal (w ij.1 ij.2) * ENNReal.ofReal _ = ENNReal.ofReal (d ij)
      rw [← ENNReal.ofReal_mul (hw.1 ij.1 ij.2)]
    _ = ENNReal.ofReal (C - H) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hd hsum.summable, hsum.tsum_eq]

theorem GibbsRelativeIdentityStatement_holds (a : HilbertBasis ℕ ℂ E) :
    SFLean.Full.Entropy.GibbsRelativeIdentityStatement a := by
  intro r e β hr hβ hh hg hS hE
  let u : ℕ → ℝ := fun j => β * e j
  have hu : Summable (fun j => Real.exp (-u j)) := by
    simpa only [u, neg_mul] using hh
  have hq : r.secondEigenvalue = gibbsWeight u := by
    funext j
    have hdiag := diagonal_of_eigenvectors r.secondBasis r.second
      r.secondEigenvalue hr.2.2.2.2 j
    have hG := diagonal_of_eigenvectors r.secondBasis r.second
      (fun j => Real.exp (-β * e j) / partition e β) hg j
    rw [hG] at hdiag
    simpa only [gibbsWeight, heatPartition, partition, u, neg_mul] using hdiag.symm
  have hp1 := eigenvalues_hasSum a r.firstBasis hr.1 r.firstEigenvalue hr.2.2.1.2
  have hb : HasSum (diagonal r.secondBasis r.first) 1 :=
    hasSum_trace_basis a r.secondBasis hr.1.1 hr.1.2
  have hH : HasSum (fun i => Real.negMulLog (r.firstEigenvalue i))
      (entropy a r.first) :=
    hasSum_entropy_eigenvalues a r.firstBasis hr.1.1 hr.1.2
      r.firstEigenvalue hr.2.2.1.2 hS.hasSum
  have hC : HasSum (fun j => StochasticOverlap.diagonal
      (basisOverlap r.firstBasis r.secondBasis) r.firstEigenvalue j *
      (-Real.log (gibbsWeight u j)))
      (β * energy r.secondBasis e r.first + Real.log (partition e β)) := by
    have h := (hE.hasSum.mul_left β).add (hb.mul_right (Real.log (partition e β)))
    convert h using 1
    · funext j
      rw [basisOverlap_diagonal r.firstBasis r.secondBasis r.first
        r.firstEigenvalue hr.2.2.1.2, log_gibbsWeight u hu]
      simp only [diagonal, u, heatPartition, partition, neg_mul]
      ring
    · simp only [energy, one_mul]
  unfold RelativePair.value
  rw [hq, relativeEntropy_eq_crossEntropy_sub_entropy r.firstBasis r.secondBasis
    r.firstEigenvalue (gibbsWeight u) hr.2.2.1.1 (gibbsWeight_pos u hu)
    hp1 (gibbsWeight_hasSum u hu) hH hC]
  congr 1
  ring

end
end SFLean.Full.W.ENW006
