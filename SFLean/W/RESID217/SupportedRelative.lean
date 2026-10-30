module

public import SFLean.W.ENW006.GibbsRelative
public import SFLean.W.ENW016.BasisIndependence

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal

namespace SFLean.Full.W.RESID217
open SFLean.Full.Entropy
open SFLean.Full.Entropy.Vendor.QuantumTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I J : Type*}

theorem supported_relative_identity
    (b : HilbertBasis I ℂ E) (c : HilbertBasis J ℂ E)
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : HasSum p 1) (hq1 : HasSum q 1)
    (hzero : ∀ i j, q j = 0 → basisOverlap b c i j * p i = 0)
    {H C : ℝ} (hH : HasSum (fun i => Real.negMulLog (p i)) H)
    (hC : HasSum (fun j => StochasticOverlap.diagonal (basisOverlap b c) p j *
      (-Real.log (q j))) C) :
    relativeEntropy b p c q = ENNReal.ofReal (C - H) := by
  let w := basisOverlap b c
  have hw : IsStochasticOverlap w := basisOverlap_stochastic b c
  have hl (j : J) : 0 ≤ -Real.log (q j) := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (hq j)
    rw [← hq1.tsum_eq]
    exact hq1.summable.le_tsum j (fun k _ => hq k)
  have hpairs := StochasticOverlap.hasSum_row_product w hw p hp1
  have hcross : HasSum
      (fun ij : I × J => w ij.1 ij.2 * p ij.1 * (-Real.log (q ij.2))) C := by
    apply (Equiv.prodComm J I).hasSum_iff.mp
    apply StochasticOverlap.hasSum_prod_nonneg
      (c := fun j => StochasticOverlap.diagonal w p j * (-Real.log (q j)))
      (fun ji => mul_nonneg (mul_nonneg (hw.1 _ _) (hp _)) (hl _)) _ hC
    intro j
    exact (hpairs.summable.prod_symm.prod_factor j).hasSum.mul_right _
  let d (ij : I × J) := w ij.1 ij.2 *
    (q ij.2 - p ij.1 + p ij.1 * (-Real.log (q ij.2)) - Real.negMulLog (p ij.1))
  have hd0 (i : I) (j : J) (hz : q j = 0) : d (i,j) = 0 := by
    by_cases hpi : p i = 0
    · simp [d, hz, hpi]
    · have hwz : w i j = 0 := (mul_eq_zero.mp (hzero i j hz)).resolve_right hpi
      simp [d, hwz]
  have hd : ∀ ij, 0 ≤ d ij := by
    intro ⟨i,j⟩
    by_cases hz : q j = 0
    · rw [hd0 i j hz]
    · exact mul_nonneg (hw.1 _ _)
        (ENW006.scalar_relative_cost_nonneg (hp _) (lt_of_le_of_ne (hq _) (Ne.symm hz)))
  have hsum : HasSum d (C - H) := by
    have h := (((StochasticOverlap.hasSum_col_product w hw q hq1).sub
      (StochasticOverlap.hasSum_row_product w hw p hp1)).add hcross).sub
      (StochasticOverlap.hasSum_row_product w hw (fun i => Real.negMulLog (p i)) hH)
    convert h using 1
    · funext ij
      dsimp only [d]
      ring
    · ring
  calc
    relativeEntropy b p c q = ∑' ij : I × J, ENNReal.ofReal (d ij) := by
      apply tsum_congr
      intro ⟨i,j⟩
      by_cases hz : q j = 0
      · rw [hd0 i j hz]
        by_cases hpi : p i = 0
        · simp [scalarRelative, hz, hpi]
        · have hwz : w i j = 0 := (mul_eq_zero.mp (hzero i j hz)).resolve_right hpi
          change ENNReal.ofReal (w i j) * scalarRelative (p i) (q j) = _
          simp [hwz]
      · rw [ENW006.scalarRelative_eq_of_pos (hp _) (lt_of_le_of_ne (hq _) (Ne.symm hz))]
        change ENNReal.ofReal (w i j) * ENNReal.ofReal _ = ENNReal.ofReal (d (i,j))
        rw [← ENNReal.ofReal_mul (hw.1 i j)]
    _ = ENNReal.ofReal (C - H) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hd hsum.summable, hsum.tsum_eq]

end SFLean.Full.W.RESID217
