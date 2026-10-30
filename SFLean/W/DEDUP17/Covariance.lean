module

public import SFLean.W.THW009.StateOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP17

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem symmetric_eq_of_compression (I : H →L[ℂ] K) (hI : Function.Injective I)
    (A B : H →L[ℂ] H) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (h : ∀ u v, inner ℂ (I.adjoint u) (A (I.adjoint v)) =
      inner ℂ (I.adjoint u) (B (I.adjoint v))) : A = B := by
  have hadj (v : K) : A (I.adjoint v) = B (I.adjoint v) := by
    apply hI
    apply ext_inner_left ℂ
    intro u
    simpa only [← ContinuousLinearMap.adjoint_inner_left] using h u v
  apply ContinuousLinearMap.ext
  intro x
  apply hI
  apply ext_inner_left ℂ
  intro u
  calc
    _ = inner ℂ (I.adjoint u) (A x) :=
      (ContinuousLinearMap.adjoint_inner_left I (A x) u).symm
    _ = inner ℂ (A (I.adjoint u)) x := (hA _ _).symm
    _ = inner ℂ (B (I.adjoint u)) x := by rw [hadj]
    _ = inner ℂ (I.adjoint u) (B x) := hB _ _
    _ = _ := ContinuousLinearMap.adjoint_inner_left I (B x) u

theorem weightedRank_summable_of_energy (w : ℕ → ℝ) (v : ℕ → H)
    (hw : ∀ n, 0 ≤ w n) (hs : Summable (fun n => w n * ‖v n‖ ^ 2)) :
    Summable (THW009.weightedRank w v) := by
  apply Summable.of_norm
  simpa only [THW009.weightedRank, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hw _), InnerProductSpace.norm_rankOne, ← pow_two] using hs

theorem weightedRank_isSymmetric (w : ℕ → ℝ) (v : ℕ → H)
    (hw : ∀ n, 0 ≤ w n) :
    (∑' n, THW009.weightedRank w v n).IsSymmetric :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (THW009.weightedRank_positive w v hw)).isSymmetric

theorem weightedRank_trace_mass (w : ℕ → ℝ) (v : ℕ → H)
    (hw : ∀ n, 0 ≤ w n) (hs : Summable (THW009.weightedRank w v))
    {ι : Type*} (b : HilbertBasis ι ℂ H) :
    (∑' i, ENNReal.ofReal (inner ℂ (b i)
      ((∑' n, THW009.weightedRank w v n) (b i))).re) =
      ∑' n, ENNReal.ofReal (w n * ‖v n‖ ^ 2) := by
  calc
    _ = ∑' i, ∑' n, ENNReal.ofReal (w n * ‖inner ℂ (b i) (v n)‖ ^ 2) := by
      apply tsum_congr
      intro i
      rw [← (THW009.weightedRank_diagonal_hasSum w v hs (b i)).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw n) (sq_nonneg _))
          (THW009.weightedRank_diagonal_hasSum w v hs (b i)).summable]
    _ = ∑' n, ∑' i, ENNReal.ofReal (w n * ‖inner ℂ (b i) (v n)‖ ^ 2) :=
      ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro n
      have hp := (OAI.HardSphere.Density.parseval b (v n)).mul_left (w n)
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun i => mul_nonneg (hw n) (sq_nonneg _)) hp.summable, hp.tsum_eq]

end SFLean.Full.W.DEDUP17
