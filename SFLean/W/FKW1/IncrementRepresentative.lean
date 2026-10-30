module

public import SFLean.Full.Contrib.FKW1.Approximation

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW1

open SFLean.Full.Contrib.FKW1

theorem measurable_gaussian_increment {N : ℕ} (t : ℝ) {f : Ambient N → ℂ}
    (hf : Measurable f) : Measurable (fun P : Ambient N × Ambient N =>
      ENNReal.ofReal (‖f (P.1 + Real.sqrt (2 * t) • P.2) - f P.1‖ ^ 2)) := by
  have hs : Continuous (fun P : Ambient N × Ambient N =>
      P.1 + Real.sqrt (2 * t) • P.2) := by fun_prop
  exact (((hf.comp hs.measurable).sub (hf.comp measurable_fst)).norm.pow_const 2).ennreal_ofReal

/-- Null changes of representatives do not change the specified Gaussian increments. -/
theorem gaussianIncrementEnergy_congr_ae {N : ℕ} (t : ℝ) {f h : Ambient N → ℂ}
    (hf : Measurable f) (hh : Measurable h) (he : f =ᵐ[ambientLaw N] h) :
    gaussianIncrementEnergy N t f = gaussianIncrementEnergy N t h := by
  let : Measure.IsAddHaarMeasure (ambientLaw N) := by unfold ambientLaw; infer_instance
  unfold gaussianIncrementEnergy
  conv_lhs => rw [lintegral_lintegral_swap (measurable_gaussian_increment t hf).aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap (measurable_gaussian_increment t hh).aemeasurable]
  apply lintegral_congr
  intro Z
  apply lintegral_congr_ae
  filter_upwards [he, (measurePreserving_add_right (ambientLaw N)
    (Real.sqrt (2 * t) • Z)).quasiMeasurePreserving.ae he] with X hX hshift
  rw [hX, hshift]

theorem gaussianIncrementEnergy_eq_freeIncrementEnergy {N : ℕ} (t : ℝ)
    {f : Ambient N → ℂ} (hf : Measurable f) (g : ContainerL2 N)
    (he : f =ᵐ[ambientLaw N] g) :
    gaussianIncrementEnergy N t f = SFLean.Full.Contrib.FKP.freeIncrementEnergy N t g :=
  gaussianIncrementEnergy_congr_ae t hf (Lp.stronglyMeasurable g).measurable he

theorem gaussianIncrementEnergy_toLp {N : ℕ} (t : ℝ) {f : Ambient N → ℂ}
    (hf : Measurable f) (hm : MemLp f 2 (ambientLaw N)) :
    gaussianIncrementEnergy N t f =
      SFLean.Full.Contrib.FKP.freeIncrementEnergy N t (hm.toLp f) :=
  gaussianIncrementEnergy_eq_freeIncrementEnergy t hf _ hm.coeFn_toLp.symm

end SFLean.Full.W.FKW1
