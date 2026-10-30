module

public import SFLean.Full.Magnetic.GeneratorNodes
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH025.KernelBorel
public import SFLean.W.OPW009.Tests
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem continuous_test {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    Continuous f := by
  exact OAI.HardSphere.continuous_of_continuous_lift hf.1.continuous

theorem finite_torusLaw (p : Problem) : IsFiniteMeasure (Operators.torusLaw p.N p.M) := by
  exact OPW009.torusLaw_finite p.N p.M

theorem probability_coordinateWiener (N : ℕ) : IsProbabilityMeasure (coordinateWiener N) := by
  unfold coordinateWiener Paths.wiener Paths.noiseLaw
  infer_instance

theorem probability_timeLaw : IsProbabilityMeasure timeLaw := by
  have hm : Measurable clampTime := by unfold clampTime; fun_prop
  refine ⟨?_⟩
  rw [timeLaw, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]
  change MeasureTheory.volume (Icc (0 : ℝ) 1) = 1
  simp

theorem measurable_liftedFreePath (p : Problem) (t : ℝ) :
    Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      liftedFreePath p t z.1 z.2) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro s
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro c
  have hrep : Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      Paths.representative p.N p.M z.1 i c) :=
    ((EuclideanSpace.proj c).continuous.measurable.comp
      ((measurable_pi_apply i).comp
        (PATH025.measurable_representative p.N p.M))).comp measurable_fst
  have hw : Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      z.2 (i,c) s) := (ContinuousMap.measurable_eval s).comp
    ((measurable_pi_apply (i,c)).comp measurable_snd)
  exact hrep.add (hw.const_mul _)

theorem measurable_euclideanArea (N : ℕ) (a : Paths.R3) :
    Measurable (fun x : Paths.ContainerPath N => euclideanArea a x) := by
  unfold euclideanArea
  apply Finset.measurable_sum
  intro i _
  apply ((PATH007.AreaBorelStatement_holds a).1).comp
  have hc : Continuous (fun x : Paths.ContainerPath N =>
      Paths.containerParticlePath N x i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_apply i).comp ContinuousEval.continuous_eval
  exact hc.measurable

theorem measurable_freePhase (p : Problem) (t : ℝ) :
    Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      freePhase p t z.1 z.2) := by
  unfold freePhase
  exact measurable_const.inner
    ((measurable_euclideanArea p.N p.center).comp (measurable_liftedFreePath p t))

theorem measurable_freePotential (p : Problem) (hp : Measurable p.potential) (t : ℝ) :
    Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      freePotential p t z.1 z.2) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  letI := probability_timeLaw
  have hm : Measurable (fun z :
      (State p × (Paths.Direction p.N → C(Paths.Time, ℝ))) × Paths.Time =>
      p.potential (Paths.projectConfiguration p.N p.M
        (liftedFreePath p t z.1.1 z.1.2 z.2))) := by
    apply hp.comp
    apply (show Continuous (Paths.projectConfiguration p.N p.M) by
      unfold Paths.projectConfiguration Paths.project; fun_prop).measurable.comp
    exact ContinuousEval.continuous_eval.measurable.comp
      (((measurable_liftedFreePath p t).comp measurable_fst).prodMk measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.const_mul t

theorem measurable_endpoint (p : Problem) (t : ℝ) :
    Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      Paths.projectConfiguration p.N p.M
        (liftedFreePath p t z.1 z.2 Paths.oneTime)) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  apply (show Continuous (Paths.projectConfiguration p.N p.M) by
    unfold Paths.projectConfiguration Paths.project; fun_prop).measurable.comp
  exact (ContinuousMap.measurable_eval Paths.oneTime).comp (measurable_liftedFreePath p t)

theorem measurable_freeAverage {p : Problem} {f : State p → ℂ}
    (hp : Measurable p.potential) (hf : Measurable f) (t : ℝ) :
    Measurable (freeAverage p t f) := by
  letI := probability_coordinateWiener p.N
  have hm := (((measurable_freePhase p t).complex_ofReal.const_mul (-Complex.I)).sub
    (measurable_freePotential p hp t).complex_ofReal).cexp
  exact (hm.mul (hf.comp (measurable_endpoint p t))).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_quadraticAverage {p : Problem} {f : State p → ℂ}
    (hp : Measurable p.potential) (hf : Measurable f) (t : ℝ) :
    Measurable (quadraticAverage p t f) := by
  letI := probability_coordinateWiener p.N
  have hφ := (measurable_freePhase p t).complex_ofReal
  have hV : Measurable (fun z : State p × (Paths.Direction p.N → C(Paths.Time, ℝ)) =>
      ((t * p.potential z.1 : ℝ) : ℂ)) :=
    ((hp.comp measurable_fst).const_mul t).complex_ofReal
  have hm := ((((measurable_const (a := (1 : ℂ))).sub (hφ.const_mul Complex.I)).sub
    ((hφ.pow_const 2).div_const 2)).sub hV).mul (hf.comp (measurable_endpoint p t))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

end SFLean.Full.W.MGX047
