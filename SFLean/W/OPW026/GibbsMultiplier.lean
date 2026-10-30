module

public import SFLean.Full.Operators.GibbsNodes
public import SFLean.Full.Operators.Easy
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW026

open SFLean.Full.Operators

theorem integral_sq_norm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : Lp ℂ 2 μ) :
    (∫ x, ‖ψ x‖ ^ 2 ∂μ) = ‖ψ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re]
  · congr 1
    funext x
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (ψ x)
  · exact L2.integrable_inner ψ ψ

theorem spectralWeightSummability {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι] :
    SpectralWeightSummabilityStatement (H := H) (ι := ι) := by
  intro D q T hfinite hZ
  have hweight (k : ℕ) : heatWeight T.val⁻¹ (minmax scalar D q k) =
      ENNReal.ofReal (spectralWeight D q T k) := by
    rw [heatWeight, ite_eq_right (hfinite k).2, ite_eq_right (hfinite k).1]
    congr 2
    simp only [div_eq_mul_inv]
    ring
  have hreal (k : ℕ) : (heatWeight T.val⁻¹ (minmax scalar D q k)).toReal =
      spectralWeight D q T k := by
    rw [hweight, ENNReal.toReal_ofReal
      (show 0 ≤ spectralWeight D q T k from Real.exp_nonneg _)]
  constructor
  · exact (ENNReal.summable_toReal hZ).congr hreal
  · calc
      _ = ∑' k, (heatWeight T.val⁻¹ (minmax scalar D q k)).toReal :=
        tsum_congr fun k => (hreal k).symm
      _ = _ := (ENNReal.tsum_toReal_eq (fun k => by
        rw [hweight]
        exact ENNReal.ofReal_ne_top)).symm

theorem multiplierIntegrability {X : Type*} [MeasurableSpace X] :
    GibbsMultiplierIntegrabilityStatement (X := X) := by
  intro μ observable C hob hbound ψ
  have hsq : Integrable (fun x => ‖ψ x‖ ^ 2) μ :=
    (Lp.memLp ψ).norm.integrable_sq
  have hi : Integrable (fun x => observable x * ‖ψ x‖ ^ 2) μ :=
    hsq.bdd_mul hob.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hbound x)
  refine ⟨hi, ?_⟩
  rw [multiplicationMoment, ite_eq_left hi]
  calc
    |∫ x, observable x * ‖ψ x‖ ^ 2 ∂μ| ≤ ∫ x, C * ‖ψ x‖ ^ 2 ∂μ := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hsq.const_mul C)
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ x‖)]
      exact mul_le_mul_of_nonneg_right (hbound x) (sq_nonneg _)
    _ = C * ‖ψ‖ ^ 2 := by rw [integral_const_mul, integral_sq_norm]

theorem GibbsMultiplierExpectationStatement_holds {X ι : Type*}
    [MeasurableSpace X] [Fintype ι] :
    SFLean.Full.Operators.GibbsMultiplierExpectationStatement (X := X) (ι := ι) := by
  intro μ D q b T observable C he hZpos hZfinite hob hbound
  have hspec := spectralJets_spec D q b he
  obtain ⟨hws, hwt⟩ := spectralWeightSummability D q T hspec.1 hZfinite
  have hmoment (k : ℕ) :
      |multiplicationMoment μ observable (scalar (spectralJets D q b k))| ≤ C := by
    have hm := (multiplierIntegrability μ observable C hob hbound
      (scalar (spectralJets D q b k))).2
    simpa only [hspec.2.2.1.norm_eq_one k, one_pow, mul_one] using hm
  have hw (k : ℕ) : 0 ≤ spectralWeight D q T k := Real.exp_nonneg _
  have hterm (k : ℕ) :
      ‖spectralWeight D q T k *
        multiplicationMoment μ observable (scalar (spectralJets D q b k))‖ ≤
      C * spectralWeight D q T k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw k)]
    exact (mul_le_mul_of_nonneg_left (hmoment k) (hw k)).trans_eq (mul_comm _ _)
  have hdom : Summable (fun k => C * spectralWeight D q T k) := hws.mul_left C
  have hsum := hdom.of_norm_bounded hterm
  refine ⟨hsum, ?_⟩
  have hnum : |∑' k, spectralWeight D q T k *
      multiplicationMoment μ observable (scalar (spectralJets D q b k))| ≤
      C * (partition scalar D q T).toReal := by
    simpa only [Real.norm_eq_abs, tsum_mul_left, hwt] using
      tsum_of_norm_bounded hdom.hasSum hterm
  have hZreal : 0 < (partition scalar D q T).toReal :=
    ENNReal.toReal_pos (ne_of_gt hZpos) hZfinite
  rw [gibbsExpectation, ite_eq_left ⟨ne_of_gt hZpos, hZfinite, hsum⟩,
    abs_div, abs_of_pos hZreal]
  exact (div_le_iff₀ hZreal).2 hnum

end SFLean.Full.W.OPW026
