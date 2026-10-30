module

public import SFLean.W.MGX067.BridgeReversal
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH006.AreaGeometry
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX067
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem measurable_bridgePotential (p : Problem) (hp : Valid p) :
    Measurable (fun x : Paths.ContainerPath p.N =>
      ∫ t, p.potential (Paths.projectConfiguration p.N p.M (x t)) ∂timeLaw) := by
  let := timeLaw_probability
  have hm : Measurable (fun z : Paths.ContainerPath p.N × Paths.Time =>
      p.potential (Paths.projectConfiguration p.N p.M (z.1 z.2))) :=
    hp.2.2.2.1.comp (by unfold Paths.projectConfiguration Paths.project; fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_bridgeSurvival (p : Problem) (hp : Valid p) :
    MeasurableSet {x : Paths.ContainerPath p.N |
      ∀ t, Paths.projectConfiguration p.N p.M (x t) ∈ p.domain} := by
  have h := (ContinuousMap.isOpen_setOfPred_range_subset hp.2.1).preimage
    (PATH011.continuous_projectedPath p.N p.M)
  simpa only [Set.preimage_ofPred_eq, Set.range_subset_iff, Paths.projectedPath,
    ContinuousMap.coe_mk] using h.measurableSet

theorem measurable_bridgeMultiplier (p : Problem) (hp : Valid p) (β : Duration) :
    Measurable (bridgeMultiplier p β) := by
  have hA : Measurable (fun x : Paths.ContainerPath p.N =>
      Paths.area p.N p.center (⟨Equiv.refl _, (Equiv.refl _).bijective⟩, x)) :=
    (PATH006.measurable_area PATH007.AreaBorelStatement_holds p.N p.center).comp
      (measurable_const.prodMk measurable_id)
  unfold bridgeMultiplier
  apply Measurable.indicator _ (measurable_bridgeSurvival p hp)
  apply Complex.measurable_exp.comp
  exact (measurable_const.mul
    (Complex.measurable_ofReal.comp (measurable_const.inner hA))).sub
      (Complex.measurable_ofReal.comp (measurable_const.mul (measurable_bridgePotential p hp)))

theorem norm_bridgeMultiplier_le (p : Problem) (hp : Valid p) (β : Duration)
    (x : Paths.ContainerPath p.N) :
    ‖bridgeMultiplier p β x‖ ≤ Real.exp (β.val*p.bound) := by
  classical
  let := timeLaw_probability
  have hi := bridgePotential_integrable p hp x
  have hlo : -(p.bound) ≤ ∫ t, p.potential
      (Paths.projectConfiguration p.N p.M (x t)) ∂timeLaw := by
    calc
      -p.bound = ∫ _ : Paths.Time, -p.bound ∂timeLaw := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) hi (ae_of_all _ fun t =>
        (abs_le.mp (hp.2.2.2.2.2.1 _)).1)
  unfold bridgeMultiplier
  by_cases hs : ∀ t, Paths.projectConfiguration p.N p.M (x t) ∈ p.domain
  · simp only [Set.indicator, Set.mem_ofPred_eq, hs, forall_const, ↓reduceIte,
      Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
      neg_zero, Complex.ofReal_re, zero_mul, Complex.neg_im, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, zero_sub]
    nlinarith [β.property]
  · simp only [Set.indicator, Set.mem_ofPred_eq, hs, ↓reduceIte, norm_zero]
    exact (Real.exp_pos _).le

theorem bridgeMultiplier_integrable (p : Problem) (hp : Valid p) (β : Duration)
    (X Y : Paths.Start p.N) :
    Integrable (bridgeMultiplier p β) (Paths.euclideanBridge p.N β X Y) := by
  have : IsProbabilityMeasure (Paths.normalizedEuclideanBridge p.N β X Y) :=
    (Paths.OAIBridge.euclidean_endpoint p.N β X Y).1
  have hweight : Paths.endpointWeight p.N β X Y ≠ ⊤ := by
    unfold Paths.endpointWeight
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (Paths.euclideanBridge p.N β X Y) := by
    unfold Paths.euclideanBridge
    exact (Paths.normalizedEuclideanBridge p.N β X Y).smul_finite hweight
  exact (integrable_const (Real.exp (β.val*p.bound))).mono'
    (measurable_bridgeMultiplier p hp β).aestronglyMeasurable
    (ae_of_all _ fun x => norm_bridgeMultiplier_le p hp β x)

end SFLean.Full.W.MGX067
