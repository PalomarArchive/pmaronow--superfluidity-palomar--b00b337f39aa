module

public import SFLean.Full.Operators.GibbsNodes
public import SFLean.Full.Operators.Easy
public import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

@[expose] public section

noncomputable section

open scoped ENNReal Topology BigOperators
open SFLean.Full.Operators

namespace SFLean.Full.Operators.Fix.Reuse.OPW023

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] in
theorem heatWeight_eq_spectralWeight (D : Set (FormJet H ι)) q (T : Temperature)
    (hf : finiteLevels scalar D q) (k : ℕ) :
    heatWeight T.val⁻¹ (minmax scalar D q k) =
      ENNReal.ofReal (spectralWeight D q T k) := by
  simp only [heatWeight, ite_eq_right (hf k).2, ite_eq_right (hf k).1, spectralWeight]
  congr 2
  simp only [div_eq_mul_inv]
  ring

omit [CompleteSpace H] in
theorem spectralWeight_hasSum (D : Set (FormJet H ι)) q (T : Temperature)
    (hf : finiteLevels scalar D q) (hZ : partition scalar D q T ≠ ⊤) :
    HasSum (spectralWeight D q T) (partition scalar D q T).toReal := by
  have hpos (k : ℕ) : 0 ≤ spectralWeight D q T k := (Real.exp_pos _).le
  have hpart : partition scalar D q T =
      ∑' k, ENNReal.ofReal (spectralWeight D q T k) := by
    unfold partition heatSum
    exact tsum_congr (heatWeight_eq_spectralWeight D q T hf)
  rw [hpart] at hZ ⊢
  have hs := ENNReal.hasSum_toReal hZ
  simpa only [ENNReal.toReal_ofReal (hpos _), ENNReal.tsum_toReal_eq
    (fun _ => ENNReal.ofReal_ne_top)] using hs

theorem rankOneSeries_summable {v : ℕ → H} (hv : ∀ k, ‖v k‖ = 1)
    {w : ℕ → ℝ} (hw : Summable w) (hpos : ∀ k, 0 ≤ w k) :
    Summable (fun k => (w k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (v k)) := by
  apply Summable.of_norm
  simpa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hpos _), hv] using hw

theorem rankOneSeries_nonneg {v : ℕ → H} (hv : ∀ k, ‖v k‖ = 1)
    {w : ℕ → ℝ} (hw : Summable w) (hpos : ∀ k, 0 ≤ w k) (f : H) :
    0 ≤ (inner ℂ f ((∑' k, (w k : ℂ) •
      InnerProductSpace.rankOne ℂ (v k) (v k)) f)).re := by
  have hs := rankOneSeries_summable hv hw hpos
  have hi := (hasSum_apply hs.hasSum f).mapL (innerSL ℂ f)
  have hr := hi.mapL Complex.reCLM
  refine le_of_le_of_eq (tsum_nonneg ?_) hr.tsum_eq
  intro k
  change 0 ≤ (inner ℂ f (((w k : ℂ) •
    InnerProductSpace.rankOne ℂ (v k) (v k)) f)).re
  rw [smul_apply, inner_smul_right,
    InnerProductSpace.inner_right_rankOne_apply, ← inner_conj_symm (v k) f,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hpos k) (sq_nonneg ‖inner ℂ f (v k)‖)

theorem rankOneSeries_apply {v : ℕ → H} (hv : Orthonormal ℂ v)
    {w : ℕ → ℝ} (hw : Summable w) (hpos : ∀ k, 0 ≤ w k) (k : ℕ) :
    (∑' j, (w j : ℂ) • InnerProductSpace.rankOne ℂ (v j) (v j)) (v k) =
      (w k : ℂ) • v k := by
  have hs := rankOneSeries_summable hv.norm_eq_one hw hpos
  rw [tsum_apply hs, tsum_eq_single k]
  · simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hv.norm_eq_one]
  · intro j hj
    simp [InnerProductSpace.rankOne_apply, hv.inner_eq_zero hj]

theorem GibbsDensityStateStatement_holds :
    SFLean.Full.Operators.GibbsDensityStateStatement (H := H) (ι := ι) := by
  intro D q b T he hZpos hZfin
  have hspec := spectralJets_spec D q b he
  have hv : Orthonormal ℂ (fun k => scalar (spectralJets D q b k)) := hspec.2.2.1
  have hw := spectralWeight_hasSum D q T hspec.1 hZfin
  have hpos (k : ℕ) : 0 ≤ spectralWeight D q T k := (Real.exp_pos _).le
  have hheat : heatOperator D q b T.val⁻¹ = ∑' k, (spectralWeight D q T k : ℂ) •
      InnerProductSpace.rankOne ℂ (scalar (spectralJets D q b k))
        (scalar (spectralJets D q b k)) := by
    simp only [heatOperator, spectralWeight, div_eq_mul_inv, neg_mul, mul_neg, mul_comm]
  have haction (k : ℕ) : heatOperator D q b T.val⁻¹ (scalar (spectralJets D q b k)) =
      (spectralWeight D q T k : ℂ) • scalar (spectralJets D q b k) := by
    rw [hheat]
    exact rankOneSeries_apply hv hw.summable hpos k
  have hZ0 : partition scalar D q T ≠ 0 := ne_of_gt hZpos
  have hZreal := ENNReal.toReal_pos hZ0 hZfin
  have hgibbs : gibbsDensity D q b T =
      ((partition scalar D q T).toReal⁻¹ : ℂ) • heatOperator D q b T.val⁻¹ := by
    simp only [gibbsDensity, ite_eq_left (And.intro hZ0 hZfin)]
  constructor
  · intro f
    rw [hgibbs, smul_apply, inner_smul_right, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hheat]
    exact mul_nonneg (inv_nonneg.mpr hZreal.le)
      (rankOneSeries_nonneg hv.norm_eq_one hw.summable hpos f)
  · have hdiag (k : ℕ) :
        (inner ℂ (scalar (spectralJets D q b k))
          (gibbsDensity D q b T (scalar (spectralJets D q b k)))).re =
        (partition scalar D q T).toReal⁻¹ * spectralWeight D q T k := by
      rw [hgibbs, smul_apply, haction, smul_smul, inner_smul_right]
      simp [inner_self_eq_norm_sq_to_K, hv.norm_eq_one, Complex.mul_re]
    simp only [hdiag]
    convert hw.mul_left (partition scalar D q T).toReal⁻¹ using 1
    exact (inv_mul_cancel₀ hZreal.ne').symm

end SFLean.Full.Operators.Fix.Reuse.OPW023
