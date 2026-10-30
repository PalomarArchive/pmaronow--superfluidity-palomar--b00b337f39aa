module

public import SFLean.W.UFK25S.GaussianKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Contrib.BHYP
open scoped ENNReal Topology BigOperators ContDiff ComplexConjugate

namespace SFLean.Full.W.UFK25S

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem freeAverage_measurable (t : ℝ) (f : Euclidean ι → ℂ) (hf : Measurable f) :
    Measurable (freeAverage ι t f) := by
  have hs : Continuous (fun p : Euclidean ι × Euclidean ι =>
      p.1 + Real.sqrt (2*t) • p.2) := by fun_prop
  exact (hf.comp hs.measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem freeAverage_bound (t : ℝ) (f : Euclidean ι → ℂ) (C : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C) (x : Euclidean ι) : ‖freeAverage ι t f x‖ ≤ C := by
  simpa only [freeAverage, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
    using norm_integral_le_of_norm_le_const (μ := stdGaussian (Euclidean ι))
      (Eventually.of_forall fun z => hf (x + Real.sqrt (2*t) • z))

theorem freeAverage_toLp (t : Paths.Duration) (f : Euclidean ι → ℂ)
    (hf : Measurable f) (hfm : MemLp f 2 (euclideanLaw ι)) (x : Euclidean ι) :
    freeAverage ι t.val (hfm.toLp f) x = freeAverage ι t.val f x := by
  rw [freeAverage_eq_kernelIntegral t _ (Lp.stronglyMeasurable _).measurable,
    freeAverage_eq_kernelIntegral t f hf]
  apply integral_congr_ae
  filter_upwards [hfm.coeFn_toLp] with y hy
  rw [hy]

theorem free_pair_eq_average (t : Paths.Duration) (f g : EuclideanL2 ι)
    (hf : Integrable (f : Euclidean ι → ℂ) (euclideanLaw ι))
    (hg : Integrable (g : Euclidean ι → ℂ) (euclideanLaw ι)) :
    (∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t) f g z
      ∂((euclideanLaw ι).prod (euclideanLaw ι))) =
      ∫ x, star (g x) * freeAverage ι t.val f x ∂euclideanLaw ι := by
  let : SFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  rw [integral_prod _ (free_pair_integrable t f g hf hg)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [kernelPair, freeKernel_eq_density, mul_assoc]
  rw [integral_const_mul, ← freeAverage_eq_kernelIntegral t _
    (Lp.stronglyMeasurable f).measurable]

theorem free_pair_conj_eq_average (t : Paths.Duration) (f g : EuclideanL2 ι)
    (hf : Integrable (f : Euclidean ι → ℂ) (euclideanLaw ι))
    (hg : Integrable (g : Euclidean ι → ℂ) (euclideanLaw ι)) :
    star (∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) univ (fun _ => 0) t) f g z
      ∂((euclideanLaw ι).prod (euclideanLaw ι))) =
      ∫ x, star (freeAverage ι t.val f x) * g x ∂euclideanLaw ι := by
  rw [free_pair_eq_average t f g hf hg]
  change conj (∫ x, conj (g x) * freeAverage ι t.val f x ∂euclideanLaw ι) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [mul_comm]

theorem scalar_integrable {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (u : HFKA02.formSubmodule G) :
    Integrable ((scalar (u : HFKA02.Jet ι) : EuclideanL2 ι) : Euclidean ι → ℂ)
      (euclideanLaw ι) := by
  let : IsLocallyFiniteMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  exact (integrableOn_Lp_of_measure_ne_top (scalar (u : HFKA02.Jet ι))
    (by norm_num) hb.measure_lt_top.ne).integrable_of_ae_notMem_eq_zero
      (HFKA02.scalar_supported hG u.property)

end SFLean.Full.W.UFK25S
