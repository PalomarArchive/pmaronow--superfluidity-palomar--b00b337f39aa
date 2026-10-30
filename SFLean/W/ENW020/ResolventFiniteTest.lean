module

public import SFLean.W.ENW020.SpectralTests

@[expose] public section

namespace SFLean.Full.W.ENW020
noncomputable section
open scoped BigOperators ComplexConjugate ENNReal
open SFLean.Full.Entropy InnerProductSpace ContinuousLinearMap

def testCoefficient (p q t : ℝ) (c : ℂ) : ℂ :=
  (((p - q) / (p + t * q) : ℝ) : ℂ) * c

theorem coefficient_value (p q t : ℝ) (c : ℂ) :
    2 * (p - q) * (conj (testCoefficient p q t c) * c).re -
      (p + t * q) * ‖testCoefficient p q t c‖ ^ 2 =
        ‖c‖ ^ 2 * ((p - q) ^ 2 / (p + t * q)) := by
  unfold testCoefficient
  have hre (α : ℝ) : (conj ((α : ℂ) * c) * c).re = α * ‖c‖ ^ 2 := by
    rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  have hn (α : ℝ) : ‖(α : ℂ) * c‖ ^ 2 = α ^ 2 * ‖c‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hre, hn]
  by_cases hd : p + t * q = 0
  · simp [hd]
  · field_simp
    ring

theorem scalarResolvent_eq_ofReal (p q t : ℝ) :
    scalarResolvent p q t = ENNReal.ofReal ((p - q) ^ 2 / (p + t * q)) := by
  unfold scalarResolvent
  split_ifs with h
  · simp [h.1, h.2]
  · rfl

theorem resolvent_denominator_nonneg (p q t : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < t) : 0 ≤ p + t * q :=
  add_nonneg hp (mul_nonneg ht.le hq)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem ResolventFiniteTestStatement_holds (a : HilbertBasis ℕ ℂ E) :
    SFLean.Full.Entropy.ResolventFiniteTestStatement a := by
  intro r hr t ht s
  let z (ij : ℕ × ℕ) := testCoefficient (r.firstEigenvalue ij.1)
    (r.secondEigenvalue ij.2) t (inner ℂ (r.firstBasis ij.1) (r.secondBasis ij.2))
  refine ⟨spectralTest r.firstBasis r.secondBasis s z, ?_, ?_⟩
  · exact finiteDimensional_sum_rankOne s
      (fun ij => z ij • r.firstBasis ij.1) (fun ij => r.secondBasis ij.2)
  · rw [finiteRankTest_spectral a r.firstBasis r.secondBasis r.first r.second
      r.firstEigenvalue r.secondEigenvalue hr.1.1.isSymmetric hr.2.2.1 hr.2.2.2]
    have he : (∑ ij ∈ s, (2 * (r.firstEigenvalue ij.1 - r.secondEigenvalue ij.2) *
        (conj (z ij) * inner ℂ (r.firstBasis ij.1) (r.secondBasis ij.2)).re -
          (r.firstEigenvalue ij.1 + t * r.secondEigenvalue ij.2) * ‖z ij‖ ^ 2)) =
        ∑ ij ∈ s, ‖inner ℂ (r.secondBasis ij.2) (r.firstBasis ij.1)‖ ^ 2 *
          ((r.firstEigenvalue ij.1 - r.secondEigenvalue ij.2) ^ 2 /
            (r.firstEigenvalue ij.1 + t * r.secondEigenvalue ij.2)) := by
      apply Finset.sum_congr rfl
      intro ij hij
      rw [norm_inner_symm]
      exact coefficient_value _ _ _ _
    rw [he, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro ij hij
      rw [scalarResolvent_eq_ofReal, ENNReal.ofReal_mul (sq_nonneg _)]
    · intro ij hij
      exact mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
        (resolvent_denominator_nonneg _ _ _ (hr.2.2.1.1 _) (hr.2.2.2.1 _) ht))

end
end SFLean.Full.W.ENW020
