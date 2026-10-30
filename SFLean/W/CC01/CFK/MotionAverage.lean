module

public import SFLean.W.SLW015.Motion
public import SFLean.W.F2OP008.Transport
public import OAI.Analysis.HardSphere.Bridges.WienerStart

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.CC01.CFK

def motion (N : ℕ) (t : ℝ) (X : Paths.Start N)
    (w : OAI.HardSphere.CoordinatePaths N) : Paths.ContainerPath N :=
  ⟨fun s i => X i + Real.sqrt (2 * t) • WithLp.toLp 2 (fun c => w (i,c) s), by fun_prop⟩

theorem motion_continuous (N : ℕ) (t : ℝ) :
    Continuous (fun p : Paths.Start N × OAI.HardSphere.CoordinatePaths N =>
      motion N t p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Paths.Start N × OAI.HardSphere.CoordinatePaths N) × Paths.Time =>
    fun i => p.1.1 i + Real.sqrt (2 * t) • WithLp.toLp 2 (fun c => p.1.2 (i,c) p.2))
  fun_prop

theorem motion_time_continuous (N : ℕ) (X : Paths.Start N)
    (w : OAI.HardSphere.CoordinatePaths N) : Continuous (fun t : ℝ => motion N t X w) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × Paths.Time =>
    fun i => X i + Real.sqrt (2 * p.1) • WithLp.toLp 2 (fun c => w (i,c) p.2))
  fun_prop

theorem motion_zero (N : ℕ) (X : Paths.Start N)
    (w : OAI.HardSphere.CoordinatePaths N) : motion N 0 X w = ContinuousMap.const _ X := by
  ext s i c
  simp [motion]

theorem motion_start (N : ℕ) (t : ℝ) (X : Paths.Start N)
    (w : OAI.HardSphere.CoordinatePaths N) (hw : ∀ p, w p (0 : Paths.Time) = 0) :
    motion N t X w 0 = X := by
  ext i c
  simp [motion, hw]

def observable (N : ℕ) (U : Set R3) (a : ℝ) (g : Ambient N → ℂ)
    (x : Paths.ContainerPath N) : ℂ :=
  (Paths.containerSurvives N Fix2.OP.unitLength a U).indicator
    (fun x => g (F2OP008.assembleConfiguration (x 1))) x

theorem observable_measurable (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (g : Ambient N → ℂ) (hg : Measurable g) : Measurable (observable N U a g) :=
  (hg.comp ((F2OP008.continuous_assembleConfiguration N).measurable.comp
    (ContinuousMap.measurable_eval (1 : Paths.Time)))).indicator
      (PATH013.DomainMeasurableStatement_holds.2 N Fix2.OP.unitLength a U hU).2.measurableSet

theorem observable_bound (N : ℕ) (U : Set R3) (a : ℝ) (g : Ambient N → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hg : ∀ X, ‖g X‖ ≤ C) (x : Paths.ContainerPath N) :
    ‖observable N U a g x‖ ≤ C := by
  by_cases hx : x ∈ Paths.containerSurvives N Fix2.OP.unitLength a U
  · simpa only [observable, indicator_of_mem hx] using hg (F2OP008.assembleConfiguration (x 1))
  · simpa only [observable, indicator_of_notMem hx, norm_zero] using hC

def motionAverage (N : ℕ) (U : Set R3) (a t : ℝ) (g : Ambient N → ℂ)
    (X : Ambient N) : ℂ :=
  ∫ w, observable N U a g (motion N t (Fix2.OP.configurationStart X) w)
    ∂OAI.HardSphere.coordinateWiener N

theorem motionAverage_measurable (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (t : ℝ) (g : Ambient N → ℂ) (hg : Measurable g) :
    Measurable (motionAverage N U a t g) := by
  have hm : StronglyMeasurable (fun p : Ambient N × OAI.HardSphere.CoordinatePaths N =>
      observable N U a g (motion N t (Fix2.OP.configurationStart p.1) p.2)) :=
    (((observable_measurable N U a hU g hg).comp (motion_continuous N t).measurable).comp
      ((F2OP008.continuous_configurationStart N).measurable.prodMap measurable_id)).stronglyMeasurable
  exact hm.integral_prod_right'.measurable

theorem motionAverage_bound (N : ℕ) (U : Set R3) (a t : ℝ) (g : Ambient N → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hg : ∀ X, ‖g X‖ ≤ C) (X : Ambient N) :
    ‖motionAverage N U a t g X‖ ≤ C := by
  simpa only [motionAverage, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := OAI.HardSphere.coordinateWiener N)
      (Filter.Eventually.of_forall fun w => observable_bound N U a g C hC hg _)

theorem observable_tendsto_zero (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (g : Ambient N → ℂ) (hg : Continuous g) (X : Ambient N)
    (w : OAI.HardSphere.CoordinatePaths N) (hw : ∀ p, w p (0 : Paths.Time) = 0) :
    Tendsto (fun t : ℝ => observable N U a g (motion N t (Fix2.OP.configurationStart X) w))
      (𝓝 0) (𝓝 ((containerAllowed N U a).indicator g X)) := by
  by_cases hX : X ∈ containerAllowed N U a
  · rw [indicator_of_mem hX]
    have he : ∀ᶠ t : ℝ in 𝓝 0,
        motion N t (Fix2.OP.configurationStart X) w ∈
          Paths.containerSurvives N Fix2.OP.unitLength a U := by
      apply (motion_time_continuous N _ w).continuousAt.preimage_mem_nhds
      apply (PATH013.DomainMeasurableStatement_holds.2 N Fix2.OP.unitLength a U hU).2.mem_nhds
      rw [motion_zero]
      exact fun s => (F2OP008.configurationStart_allowed N U a X).mpr hX
    have hl := (hg.comp ((F2OP008.continuous_assembleConfiguration N).comp
      ((continuous_eval_const (1 : Paths.Time)).comp
        (motion_time_continuous N (Fix2.OP.configurationStart X) w)))).tendsto (0 : ℝ)
    simp only [Function.comp_def, motion_zero, ContinuousMap.const_apply,
      F2OP008.assemble_configurationStart] at hl
    apply hl.congr'
    filter_upwards [he] with t ht
    simp only [observable, indicator_of_mem ht]
  · rw [indicator_of_notMem hX]
    apply tendsto_const_nhds.congr'
    apply Filter.Eventually.of_forall
    intro t
    symm
    apply indicator_of_notMem
    intro hs
    apply hX
    apply (F2OP008.configurationStart_allowed N U a X).mp
    simpa only [motion_start N t _ w hw] using hs (0 : Paths.Time)

theorem motionAverage_zero_outside (N : ℕ) (U : Set R3) (a t : ℝ)
    (g : Ambient N → ℂ) (X : Ambient N) (hX : X ∉ containerAllowed N U a) :
    motionAverage N U a t g X = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [OAI.HardSphere.coordinateWiener_start_zero N] with w hw
  apply indicator_of_notMem
  intro hs
  apply hX
  apply (F2OP008.configurationStart_allowed N U a X).mp
  simpa only [motion_start N t _ w hw] using hs (0 : Paths.Time)

theorem motionAverage_tendsto_zero (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (g : Ambient N → ℂ) (hg : Continuous g) (C : ℝ) (hC : 0 ≤ C)
    (hgC : ∀ X, ‖g X‖ ≤ C) (X : Ambient N) :
    Tendsto (fun t : ℝ => motionAverage N U a t g X) (𝓝 0)
      (𝓝 ((containerAllowed N U a).indicator g X)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (μ := OAI.HardSphere.coordinateWiener N)
    (F := fun t w => observable N U a g (motion N t (Fix2.OP.configurationStart X) w))
    (f := fun _ => (containerAllowed N U a).indicator g X)
    (Filter.Eventually.of_forall fun t => ((observable_measurable N U a hU g hg.measurable).comp
      ((motion_continuous N t).measurable.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ =>
      observable_bound N U a g C hC hgC _) (integrable_const _)
    ((OAI.HardSphere.coordinateWiener_start_zero N).mono fun w hw =>
      observable_tendsto_zero N U a hU g hg X w hw)
  simpa only [motionAverage, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul] using h

end SFLean.Full.W.CC01.CFK
