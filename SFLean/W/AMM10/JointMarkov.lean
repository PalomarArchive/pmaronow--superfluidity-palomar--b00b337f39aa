module

public import SFLean.W.AMM10.Iteration

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.W.AMM10
open SFLean.Full.Defs.Paths (Time R3)
open SFLean.Full.Thermal.Slab

@[fun_prop] theorem firstExitStop_measurable : Measurable firstExitStop := by
  have hc : Continuous clampTime := by unfold clampTime; fun_prop
  exact hc.measurable.comp ((F2SAN005.measurable_exitTime 1).min measurable_const)

@[fun_prop] theorem stoppedPath_continuous :
    Continuous (fun p : SinglePath × Time => stoppedPath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (SinglePath × Time) × Time =>
    p.1.1 (clampTime (min p.2.val p.1.2.val)))
  unfold clampTime
  fun_prop

@[fun_prop] theorem futurePath_continuous :
    Continuous (fun p : SinglePath × Time => futurePath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (SinglePath × Time) × Time =>
    p.1.1 (clampTime (p.1.2.val+(1-p.1.2.val)*p.2.val)))
  unfold clampTime
  fun_prop

@[fun_prop] theorem assemble_all_continuous : Continuous
    (fun p : (ℝ × R3) × (Fin 3 → C(Time, ℝ)) => AFC.assemble p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ((ℝ × R3) × (Fin 3 → C(Time, ℝ))) × Time =>
    p.1.1.2+Real.sqrt (2*p.1.1.1) • WithLp.toLp 2 (fun j => p.1.2 j p.2))
  fun_prop

def stoppingData (z : SinglePath) : Time × SinglePath :=
  (firstExitStop z, stoppedPath z (firstExitStop z))
def stoppingPair (z : SinglePath) : (Time × SinglePath) × SinglePath :=
  (stoppingData z, futurePath z (firstExitStop z))
def restartPair (u : ℝ) (p : SinglePath × (Fin 3 → C(Time, ℝ))) :
    (Time × SinglePath) × SinglePath :=
  (stoppingData p.1, AFC.assemble (u*(1-(firstExitStop p.1).val))
    (p.1 (firstExitStop p.1)) p.2)

@[fun_prop] theorem stoppingData_measurable : Measurable stoppingData := by
  exact firstExitStop_measurable.prodMk
    (stoppedPath_continuous.measurable.comp (measurable_id.prodMk firstExitStop_measurable))

@[fun_prop] theorem stoppingPair_measurable : Measurable stoppingPair := by
  exact stoppingData_measurable.prodMk
    (futurePath_continuous.measurable.comp (measurable_id.prodMk firstExitStop_measurable))

@[fun_prop] theorem restartPair_measurable (u : ℝ) : Measurable (restartPair u) := by
  have hstop : Measurable (fun p : SinglePath × (Fin 3 → C(Time, ℝ)) => firstExitStop p.1) :=
    firstExitStop_measurable.comp measurable_fst
  have hev : Measurable (fun p : SinglePath × (Fin 3 → C(Time, ℝ)) =>
      p.1 (firstExitStop p.1)) := by fun_prop
  exact (stoppingData_measurable.comp measurable_fst).prodMk
    (assemble_all_continuous.measurable.comp
      (((measurable_const.mul (measurable_const.sub hstop.subtype_val)).prodMk hev).prodMk
        measurable_snd))

theorem stopped_joint_markov (hmarkov : StrongMarkovExitStatement)
    (u : ℝ) (hu : 0 < u) (y : R3)
    (H : (Time × SinglePath) × SinglePath → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ z, H (stoppingPair z) ∂motion u y) =
      ∫⁻ z, ∫⁻ w, H (stoppingData z, w)
        ∂motion (u*(1-(firstExitStop z).val)) (z (firstExitStop z)) ∂motion u y := by
  have : IsProbabilityMeasure SFLean.Full.Defs.Paths.wiener := by
    change IsProbabilityMeasure OAI.HardSphere.Wiener.wiener
    infer_instance
  have : IsProbabilityMeasure AFC.coordinateLaw := by unfold AFC.coordinateLaw; infer_instance
  have : IsProbabilityMeasure (motion u y) := AFC.motion_probability u y
  have : IsProbabilityMeasure ((motion u y).map stoppingPair) :=
    (Measure.isProbabilityMeasure_map_iff stoppingPair_measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure
      (((motion u y).prod AFC.coordinateLaw).map (restartPair u)) :=
    (Measure.isProbabilityMeasure_map_iff (restartPair_measurable u).aemeasurable).mpr inferInstance
  have heq : (motion u y).map stoppingPair =
      ((motion u y).prod AFC.coordinateLaw).map (restartPair u) := by
    apply Measure.ext_prod
    intro S T hS hT
    let f : Time × SinglePath → ℝ≥0∞ := S.indicator (fun _ => 1)
    let g : SinglePath → ℝ≥0∞ := T.indicator (fun _ => 1)
    let F : (Time × SinglePath) × SinglePath → ℝ≥0∞ := fun p => f p.1*g p.2
    have hf : Measurable f := measurable_const.indicator hS
    have hg : Measurable g := measurable_const.indicator hT
    have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    have hrect : F = (S ×ˢ T).indicator (fun _ => 1) := by
      funext p
      by_cases hp : p.1 ∈ S <;> by_cases hq : p.2 ∈ T <;>
        simp [F, f, g, Set.indicator, hp, hq]
    calc
      _ = ∫⁻ p, F p ∂(motion u y).map stoppingPair := by
        rw [hrect, lintegral_indicator_const (hS.prod hT), one_mul]
      _ = ∫⁻ z, f (stoppingData z)*g (futurePath z (firstExitStop z)) ∂motion u y := by
        rw [lintegral_map hF stoppingPair_measurable]
        rfl
      _ = ∫⁻ z, f (stoppingData z)*
          (∫⁻ w, g w ∂motion (u*(1-(firstExitStop z).val)) (z (firstExitStop z)))
          ∂motion u y := hmarkov u hu y f g hf hg
      _ = ∫⁻ p, F p ∂((motion u y).prod AFC.coordinateLaw).map (restartPair u) := by
        rw [lintegral_map hF (restartPair_measurable u),
          lintegral_prod (fun p => F (restartPair u p))
            (hF.comp (restartPair_measurable u)).aemeasurable]
        apply lintegral_congr
        intro z
        change f (stoppingData z)*
            (∫⁻ w, g w ∂motion (u*(1-(firstExitStop z).val)) (z (firstExitStop z))) =
          ∫⁻ w, f (stoppingData z)*g (AFC.assemble (u*(1-(firstExitStop z).val))
            (z (firstExitStop z)) w) ∂AFC.coordinateLaw
        rw [lintegral_const_mul (f := fun w => g (AFC.assemble
            (u*(1-(firstExitStop z).val)) (z (firstExitStop z)) w)) _
          (hg.comp (AFC.assemble_continuous _ _).measurable),
          AFC.motion_coordinate, lintegral_map hg (AFC.assemble_continuous _ _).measurable]
      _ = _ := by rw [hrect, lintegral_indicator_const (hS.prod hT), one_mul]
  have h := congrArg (fun ν => ∫⁻ p, H p ∂ν) heq
  rw [lintegral_map hH stoppingPair_measurable,
    lintegral_map hH (restartPair_measurable u),
    lintegral_prod (fun p => H (restartPair u p))
      (hH.comp (restartPair_measurable u)).aemeasurable] at h
  rw [h]
  apply lintegral_congr
  intro z
  rw [AFC.motion_coordinate, lintegral_map (f := fun w => H (stoppingData z,w))
    (hH.comp (measurable_const.prodMk measurable_id))
    (AFC.assemble_continuous _ _).measurable]
  rfl

end SFLean.Full.W.AMM10
