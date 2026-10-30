module

public import SFLean.W.HFKA01.ConvolutionBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01



theorem kernelConvolution_increment {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (g : EuclideanL2 ι) (X d : Euclidean ι) :
    kernelConvolution ι φ g (X + d) - kernelConvolution ι φ g X =
      kernelConvolution ι φ (fun Y => g (Y + d) - g Y) X := by
  unfold kernelConvolution
  rw [← integral_sub (kernelConvolution_integrable hφ hc (Lp.memLp g) (X + d))
    (kernelConvolution_integrable hφ hc (Lp.memLp g) X)]
  apply integral_congr_ae
  filter_upwards [] with Y
  rw [smul_sub]
  congr 2
  congr 1
  abel

/-- Convolution contracts the concrete Gaussian increment energy at every time. -/
theorem kernelConvolution_increment_energy_le {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Euclidean ι → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hn : ∀ Y, 0 ≤ φ Y)
    (h1 : (∫ Y, φ Y ∂euclideanLaw ι) = 1) (g : EuclideanL2 ι) (t : ℝ) :
    gaussianIncrementEnergy ι t (kernelConvolution ι φ g) ≤
      SFLean.Full.Contrib.HFKA.freeIncrementEnergy ι t g := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  let : SFinite ((euclideanLaw ι).prod (stdGaussian (Euclidean ι))) := by
    unfold euclideanLaw
    infer_instance
  let d (Z : Euclidean ι) := Real.sqrt (2 * t) • Z
  let F (P : Euclidean ι × Euclidean ι) (Y : Euclidean ι) : ℝ≥0∞ :=
    ENNReal.ofReal (φ Y) *
      ENNReal.ofReal (‖g ((P.1 - Y) + d P.2) - g (P.1 - Y)‖ ^ 2)
  have hm : Measurable (Function.uncurry F) := by
    have ha : Continuous (fun Q : (Euclidean ι × Euclidean ι) × Euclidean ι =>
        (Q.1.1 - Q.2) + d Q.1.2) := by dsimp only [d]; fun_prop
    have hb : Continuous (fun Q : (Euclidean ι × Euclidean ι) × Euclidean ι =>
        Q.1.1 - Q.2) := by fun_prop
    exact (hφ.measurable.comp measurable_snd).ennreal_ofReal.mul
      (((((Lp.stronglyMeasurable g).measurable.comp ha.measurable).sub
        ((Lp.stronglyMeasurable g).measurable.comp hb.measurable)).norm.pow_const 2).ennreal_ofReal)
  have hp (X Z : Euclidean ι) :
      ENNReal.ofReal (‖kernelConvolution ι φ g (X + d Z) - kernelConvolution ι φ g X‖ ^ 2) ≤
        ∫⁻ Y, F (X, Z) Y ∂euclideanLaw ι := by
    have hg : MemLp (fun Y : Euclidean ι => g (Y + d Z) - g Y) 2 (euclideanLaw ι) :=
      ((Lp.memLp g).comp_measurePreserving (measurePreserving_add_right (euclideanLaw ι) (d Z))).sub
        (Lp.memLp g)
    rw [kernelConvolution_increment hφ hc g X (d Z)]
    calc
      _ ≤ ENNReal.ofReal (∫ Y, φ Y * ‖g ((X - Y) + d Z) - g (X - Y)‖ ^ 2
          ∂euclideanLaw ι) :=
        ENNReal.ofReal_le_ofReal (kernelConvolution_norm_sq_le hφ hc hn h1 hg X)
      _ = _ := by
        rw [ofReal_integral_eq_lintegral_ofReal
          (kernelConvolution_sq_integrable hφ hc hg X)
          (Eventually.of_forall fun Y => mul_nonneg (hn Y) (sq_nonneg _))]
        simp only [F, ENNReal.ofReal_mul (hn _)]
  have hshift (Y : Euclidean ι) :
      (∫⁻ P : Euclidean ι × Euclidean ι,
        ENNReal.ofReal (‖g ((P.1 - Y) + d P.2) - g (P.1 - Y)‖ ^ 2)
          ∂(euclideanLaw ι).prod (stdGaussian (Euclidean ι))) =
        SFLean.Full.Contrib.HFKA.freeIncrementEnergy ι t g := by
    have hs : Measurable (fun P : Euclidean ι × Euclidean ι =>
        ENNReal.ofReal (‖g ((P.1 - Y) + d P.2) - g (P.1 - Y)‖ ^ 2)) := by
      have ha : Continuous (fun P : Euclidean ι × Euclidean ι => (P.1 - Y) + d P.2) := by
        dsimp only [d]; fun_prop
      have hb : Continuous (fun P : Euclidean ι × Euclidean ι => P.1 - Y) := by fun_prop
      exact (((((Lp.stronglyMeasurable g).measurable.comp ha.measurable).sub
        ((Lp.stronglyMeasurable g).measurable.comp hb.measurable)).norm.pow_const 2).ennreal_ofReal)
    rw [lintegral_prod _ hs.aemeasurable]
    exact (measurePreserving_sub_right (euclideanLaw ι) Y).lintegral_comp_emb
      (Homeomorph.subRight Y).measurableEmbedding
      (fun X => ∫⁻ Z, ENNReal.ofReal (‖g (X + d Z) - g X‖ ^ 2)
        ∂stdGaussian (Euclidean ι))
  have hmass : (∫⁻ Y, ENNReal.ofReal (φ Y) ∂euclideanLaw ι) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hφ.integrable_of_hasCompactSupport hc)
      (Eventually.of_forall hn), h1, ENNReal.ofReal_one]
  have hFm : Measurable (fun P : Euclidean ι × Euclidean ι => ∫⁻ Y, F P Y ∂euclideanLaw ι) :=
    hm.lintegral_prod_right
  calc
    _ ≤ ∫⁻ P, ∫⁻ Y, F P Y ∂euclideanLaw ι
        ∂(euclideanLaw ι).prod (stdGaussian (Euclidean ι)) := by
      rw [lintegral_prod (μ := euclideanLaw ι) (ν := stdGaussian (Euclidean ι)) _ hFm.aemeasurable]
      exact lintegral_mono fun X => lintegral_mono fun Z => hp X Z
    _ = ∫⁻ Y, ENNReal.ofReal (φ Y) *
        SFLean.Full.Contrib.HFKA.freeIncrementEnergy ι t g ∂euclideanLaw ι := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      apply lintegral_congr
      intro Y
      simp only [F]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift]
    _ = _ := by
      rw [lintegral_mul_const _ hφ.measurable.ennreal_ofReal, hmass, one_mul]


end SFLean.Full.W.HFKA01
