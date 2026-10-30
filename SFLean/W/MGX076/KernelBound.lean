module

public import SFLean.Full.Magnetic.KernelInputs
public import SFLean.W.PATH005.Kernel
public import SFLean.W.PATH025.KernelBorel
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX076
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem timeLaw_probability : IsProbabilityMeasure timeLaw := by
  have hm : Measurable clampTime := by
    unfold clampTime
    fun_prop
  constructor
  rw [timeLaw, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Operators.realLebesgue,
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]
  norm_num

theorem measurable_bridgeMultiplier (h1 : N1BorelStatement) (p : Problem)
    (hp : Valid p) (β : Duration) : Measurable (bridgeMultiplier p β) := by
  have hparticle (i : Fin p.N) :
      Continuous (fun x : Paths.ContainerPath p.N => Paths.containerParticlePath p.N x i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Paths.ContainerPath p.N × Paths.Time => z.1 z.2 i)
    fun_prop
  have harea : Measurable (fun x : Paths.ContainerPath p.N =>
      Paths.area p.N p.center (⟨Equiv.refl _, (Equiv.refl _).bijective⟩, x)) :=
    Finset.measurable_fun_sum _ fun i _ => (h1 p.center).1.comp (hparticle i).measurable
  have heval : Measurable (fun z : Paths.ContainerPath p.N × Paths.Time =>
      Paths.projectConfiguration p.N p.M (z.1 z.2)) := by
    unfold Paths.projectConfiguration Paths.project
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro c
    exact (by fun_prop : Continuous (fun z : Paths.ContainerPath p.N × Paths.Time =>
      (z.1 z.2 i c : AddCircle p.M.val))).measurable
  have hpot := hp.2.2.2.1.comp heval
  have htime : SFinite timeLaw := by
    unfold timeLaw Operators.realLebesgue
    infer_instance
  have hint : Measurable (fun x : Paths.ContainerPath p.N =>
      ∫ s, p.potential (Paths.projectConfiguration p.N p.M (x s)) ∂timeLaw) :=
    hpot.stronglyMeasurable.integral_prod_right'.measurable
  have hsurv : MeasurableSet {x : Paths.ContainerPath p.N | ∀ s,
      Paths.projectConfiguration p.N p.M (x s) ∈ p.domain} := by
    have h := (survivalMeasurable p hp).preimage
      (SFLean.Full.W.PATH025.continuous_projectedPath p.N p.M).measurable
    exact h
  unfold bridgeMultiplier
  apply Measurable.indicator _ hsurv
  exact Complex.measurable_exp.comp
    ((measurable_const.mul (measurable_const.inner harea).complex_ofReal).sub
      (measurable_const.mul hint).complex_ofReal)

theorem measurable_kernel (h1 : N1BorelStatement) (p : Problem)
    (hp : Valid p) (β : Duration) :
    Measurable (fun z : State p × State p => kernel p β z.1 z.2) := by
  have hrep : Measurable (fun z : State p × State p =>
      (Paths.representative p.N p.M z.1, Paths.representative p.N p.M z.2)) :=
    ((SFLean.Full.W.PATH025.measurable_representative p.N p.M).comp measurable_fst).prodMk
      ((SFLean.Full.W.PATH025.measurable_representative p.N p.M).comp measurable_snd)
  let κ : ProbabilityTheory.Kernel (Paths.Start p.N × Paths.Start p.N)
      (Paths.ContainerPath p.N) :=
    ⟨fun z => Paths.euclideanBridge p.N β z.1 z.2,
      SFLean.Full.W.PATH005.measurable_euclidean_bridge p.N β⟩
  have hm :=
    ((measurable_bridgeMultiplier h1 p hp β).stronglyMeasurable.integral_kernel
      (κ := κ)).measurable
  simpa only [kernel, κ, ProbabilityTheory.Kernel.coe_mk, Function.comp_def] using hm.comp hrep

theorem bridge_potential_integrable (p : Problem) (hp : Valid p)
    (x : Paths.ContainerPath p.N) :
    Integrable (fun s => p.potential (Paths.projectConfiguration p.N p.M (x s))) timeLaw := by
  let := timeLaw_probability
  have hm : Measurable (fun s : Paths.Time => Paths.projectConfiguration p.N p.M (x s)) := by
    unfold Paths.projectConfiguration Paths.project
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro c
    exact (by fun_prop : Continuous (fun s : Paths.Time => (x s i c : AddCircle p.M.val))).measurable
  refine (integrable_const p.bound).mono' (hp.2.2.2.1.comp hm).aestronglyMeasurable ?_
  exact ae_of_all _ fun s => by
    simpa only [Real.norm_eq_abs] using hp.2.2.2.2.2.1
      (Paths.projectConfiguration p.N p.M (x s))

theorem norm_bridgeMultiplier_le (p : Problem) (hp : Valid p) (β : Duration)
    (x : Paths.ContainerPath p.N) :
    ‖bridgeMultiplier p β x‖ ≤ Real.exp (β.val * p.bound) := by
  let := timeLaw_probability
  have hint : ‖∫ s, p.potential (Paths.projectConfiguration p.N p.M (x s)) ∂timeLaw‖ ≤
      p.bound := by
    simpa using norm_integral_le_of_norm_le_const (μ := timeLaw)
      (f := fun s => p.potential (Paths.projectConfiguration p.N p.M (x s))) (C := p.bound)
      (ae_of_all _ fun s => (by
        simpa only [Real.norm_eq_abs] using hp.2.2.2.2.2.1
          (Paths.projectConfiguration p.N p.M (x s))))
  classical
  unfold bridgeMultiplier
  by_cases hx : ∀ s, Paths.projectConfiguration p.N p.M (x s) ∈ p.domain
  · rw [Set.indicator_of_mem (show x ∈ {x : Paths.ContainerPath p.N | ∀ s,
        Paths.projectConfiguration p.N p.M (x s) ∈ p.domain} from hx)]
    rw [Complex.norm_exp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.ofReal_re, Complex.neg_im, Complex.I_im, Complex.ofReal_im,
      neg_zero, zero_mul, mul_zero, sub_zero]
    apply Real.exp_le_exp.mpr
    have hlo := (abs_le.mp hint).1
    nlinarith [β.property]
  · rw [Set.indicator_of_notMem (show x ∉ {x : Paths.ContainerPath p.N | ∀ s,
        Paths.projectConfiguration p.N p.M (x s) ∈ p.domain} from hx), norm_zero]
    exact (Real.exp_pos _).le

theorem bridge_integrable (h1 : N1BorelStatement) (p : Problem) (hp : Valid p)
    (β : Duration) (X Y : Paths.Start p.N) :
    Integrable (bridgeMultiplier p β) (Paths.euclideanBridge p.N β X Y) := by
  have hfinite : IsFiniteMeasure (Paths.euclideanBridge p.N β X Y) :=
    ⟨by rw [SFLean.Full.W.PATH005.euclidean_bridge_univ]
        exact (SFLean.Full.W.PATH005.endpoint_weight_ne_top p.N β X Y).lt_top⟩
  exact (integrable_const (Real.exp (β.val * p.bound))).mono'
    (measurable_bridgeMultiplier h1 p hp β).aestronglyMeasurable
    (ae_of_all _ fun x => norm_bridgeMultiplier_le p hp β x)

theorem diagonal_weight_toReal (N : ℕ) (β : Duration) :
    (Paths.endpointWeight N β 0 0).toReal =
      Real.rpow (4 * Real.pi * β.val) (-(3 * (N : ℝ)) / 2) := by
  have hβ := β.property
  simp only [Paths.endpointWeight, Pi.zero_apply, sub_self, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal
      (SFLean.Full.W.PATH005.heatDensity_pos β 0).le]
  simp only [Paths.heatDensity, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul_natCast (x := 4 * Real.pi * β.val) (by positivity) (-3/2 : ℝ) N]
  congr 1
  ring

theorem kernel_norm_le (p : Problem) (hp : Valid p) (β : Duration) (X Y : State p) :
    ‖kernel p β X Y‖ ≤ Real.exp (β.val * p.bound) *
      Real.rpow (4 * Real.pi * β.val) (-(3 * (p.N : ℝ)) / 2) := by
  let U := Paths.representative p.N p.M X
  let V := Paths.representative p.N p.M Y
  have hfinite : IsFiniteMeasure (Paths.euclideanBridge p.N β U V) :=
    ⟨by rw [SFLean.Full.W.PATH005.euclidean_bridge_univ]
        exact (SFLean.Full.W.PATH005.endpoint_weight_ne_top p.N β U V).lt_top⟩
  have hmass : (Paths.euclideanBridge p.N β U V).real univ ≤
      Real.rpow (4 * Real.pi * β.val) (-(3 * (p.N : ℝ)) / 2) := by
    rw [measureReal_def, SFLean.Full.W.PATH005.euclidean_bridge_univ,
      ← diagonal_weight_toReal p.N β]
    exact ENNReal.toReal_mono (SFLean.Full.W.PATH005.endpoint_weight_ne_top p.N β 0 0)
      (SFLean.Full.W.PATH005.endpoint_weight_le p.N β U V)
  exact (norm_integral_le_of_norm_le_const (μ := Paths.euclideanBridge p.N β U V)
    (ae_of_all _ fun x => norm_bridgeMultiplier_le p hp β x)).trans
      (mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le)

theorem N16KernelBoundStatement_holds : SFLean.Full.Magnetic.N16KernelBoundStatement := by
  intro h1 _hcell p hp β
  refine ⟨measurable_kernel h1 p hp β, ?_⟩
  intro X Y _hX _hY
  exact ⟨bridge_integrable h1 p hp β _ _, kernel_norm_le p hp β X Y⟩

end SFLean.Full.W.MGX076
