module

public import SFLean.W.HFKA01.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01



theorem measurable_gaussian_increment {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℝ) {f : Euclidean ι → ℂ}
    (hf : Measurable f) : Measurable (fun P : Euclidean ι × Euclidean ι =>
      ENNReal.ofReal (‖f (P.1 + Real.sqrt (2 * t) • P.2) - f P.1‖ ^ 2)) := by
  have hs : Continuous (fun P : Euclidean ι × Euclidean ι =>
      P.1 + Real.sqrt (2 * t) • P.2) := by fun_prop
  exact (((hf.comp hs.measurable).sub (hf.comp measurable_fst)).norm.pow_const 2).ennreal_ofReal

/-- Null changes of representatives do not change the specified Gaussian increments. -/
theorem gaussianIncrementEnergy_congr_ae {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℝ) {f h : Euclidean ι → ℂ}
    (hf : Measurable f) (hh : Measurable h) (he : f =ᵐ[euclideanLaw ι] h) :
    gaussianIncrementEnergy ι t f = gaussianIncrementEnergy ι t h := by
  let : Measure.IsAddHaarMeasure (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  unfold gaussianIncrementEnergy
  conv_lhs => rw [lintegral_lintegral_swap (measurable_gaussian_increment t hf).aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap (measurable_gaussian_increment t hh).aemeasurable]
  apply lintegral_congr
  intro Z
  apply lintegral_congr_ae
  filter_upwards [he, (measurePreserving_add_right (euclideanLaw ι)
    (Real.sqrt (2 * t) • Z)).quasiMeasurePreserving.ae he] with X hX hshift
  rw [hX, hshift]

theorem gaussianIncrementEnergy_eq_freeIncrementEnergy {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℝ)
    {f : Euclidean ι → ℂ} (hf : Measurable f) (g : EuclideanL2 ι)
    (he : f =ᵐ[euclideanLaw ι] g) :
    gaussianIncrementEnergy ι t f = SFLean.Full.Contrib.HFKA.freeIncrementEnergy ι t g :=
  gaussianIncrementEnergy_congr_ae t hf (Lp.stronglyMeasurable g).measurable he

theorem gaussianIncrementEnergy_toLp {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℝ) {f : Euclidean ι → ℂ}
    (hf : Measurable f) (hm : MemLp f 2 (euclideanLaw ι)) :
    gaussianIncrementEnergy ι t f =
      SFLean.Full.Contrib.HFKA.freeIncrementEnergy ι t (hm.toLp f) :=
  gaussianIncrementEnergy_eq_freeIncrementEnergy t hf _ hm.coeFn_toLp.symm


end SFLean.Full.W.HFKA01
