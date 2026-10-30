module

public import SFLean.W.MGX103.Chart
public import SFLean.W.MGX103.Pairing
public import SFLean.W.PATH007.AreaBorel
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX103
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem timeLaw_probability : IsProbabilityMeasure timeLaw := by
  have hm : Measurable clampTime := by
    apply Continuous.measurable
    exact Continuous.subtype_mk (by fun_prop) _
  have hmass : (Operators.realLebesgue.restrict (Icc 0 1)) univ = 1 := by
    simp [Operators.realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]
  let : IsProbabilityMeasure (Operators.realLebesgue.restrict (Icc 0 1)) := ⟨hmass⟩
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

theorem measurable_pathArea (p : Problem) : Measurable (pathArea p) := by
  apply Finset.measurable_sum
  intro i hi
  apply ((SFLean.Full.W.PATH007.AreaBorelStatement_holds p.center).1).comp
  have hc : Continuous (fun y : Paths.ContainerPath p.N => Paths.containerParticlePath p.N y i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Paths.ContainerPath p.N × Paths.Time => z.1 z.2 i)
    fun_prop
  exact hc.measurable.comp (measurable_chartPath p)

theorem potential_integrable (p : Problem) (hp : Valid p) (x : Path p) :
    Integrable (fun s => p.potential (x s)) timeLaw := by
  let := timeLaw_probability
  obtain ⟨_, _, _, hV, _, hb, _, _⟩ := hp
  exact Integrable.of_bound (hV.comp x.continuous.measurable).aestronglyMeasurable p.bound
    (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hb (x s))

theorem measurable_potentialIntegral (p : Problem) (hp : Valid p) (t : ℝ) :
    Measurable (potentialIntegral p t) := by
  let := timeLaw_probability
  obtain ⟨_, _, _, hV, _, _, _, _⟩ := hp
  have hj : Measurable (fun z : Path p × Paths.Time => p.potential (z.1 z.2)) :=
    hV.comp (by fun_prop : Continuous (fun z : Path p × Paths.Time => z.1 z.2)).measurable
  exact measurable_const.mul hj.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_multiplier (p : Problem) (hp : Valid p) (t : ℝ) :
    Measurable (multiplier p t) := by
  apply Measurable.indicator _ (survivalMeasurable p hp)
  apply Complex.continuous_exp.measurable.comp
  apply Measurable.sub
  · apply measurable_const.mul
    exact Complex.continuous_ofReal.measurable.comp
      ((continuous_const.inner continuous_id).measurable.comp (measurable_pathArea p))
  · exact Complex.continuous_ofReal.measurable.comp (measurable_potentialIntegral p hp t)

theorem multiplier_bound (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t)
    (x : Path p) : ‖multiplier p t x‖ ≤ Real.exp (p.bound * t) := by
  classical
  let := timeLaw_probability
  have hi := potential_integrable p hp x
  obtain ⟨_, _, _, _, _, hb, _, _⟩ := hp
  have hlo : -p.bound ≤ ∫ s, p.potential (x s) ∂timeLaw := by
    calc
      -p.bound = ∫ _ : Paths.Time, -p.bound ∂timeLaw := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) hi
        (Eventually.of_forall fun s => (abs_le.mp (hb (x s))).1)
  by_cases hx : x ∈ survival p
  · rw [multiplier, indicator_of_mem hx, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.ofReal_re, Complex.neg_im, Complex.I_im, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, neg_zero, zero_sub]
    unfold potentialIntegral
    nlinarith [mul_le_mul_of_nonneg_left hlo ht]
  · rw [multiplier, indicator_of_notMem hx, norm_zero]
    exact (Real.exp_pos _).le

theorem N8MultiplierStatement_holds : SFLean.Full.Magnetic.N8MultiplierStatement := by
  intro _ _ p hp t ht
  exact ⟨measurable_multiplier p hp t, multiplier_bound p hp t ht,
    potential_integrable p hp⟩

end SFLean.Full.W.MGX103
