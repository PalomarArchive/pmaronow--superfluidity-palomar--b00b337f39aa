module

public import SFLean.Full.Thermal.Slab.MarkovNodes
public import SFLean.W.F2SAN005.ExitMeasurable
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.W.AMM48
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (Time R3 Noise noiseLaw wienerPath)

def noise3 : Measure (Fin 3 → Noise) := Measure.pi (fun _ => noiseLaw)

theorem noise3_probability : IsProbabilityMeasure noise3 := by
  have : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  unfold noise3
  infer_instance

theorem continuous_stoppedPath :
    Continuous (fun p : SinglePath × Time => stoppedPath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (SinglePath × Time) × Time =>
    p.1.1 (clampTime (min p.2.val p.1.2.val)))
  unfold clampTime
  fun_prop

theorem continuous_futurePath :
    Continuous (fun p : SinglePath × Time => futurePath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (SinglePath × Time) × Time =>
    p.1.1 (clampTime (p.1.2.val + (1-p.1.2.val)*p.2.val)))
  unfold clampTime
  fun_prop

theorem measurable_firstExitStop : Measurable firstExitStop := by
  have hc : Continuous clampTime := by unfold clampTime; fun_prop
  exact hc.measurable.comp
    ((SFLean.Full.W.F2SAN005.measurable_exitTime 1).min measurable_const)

theorem measurable_gridExitStop (m : ℕ) : Measurable (gridExitStop m) := by
  have hc : Continuous clampTime := by unfold clampTime; fun_prop
  unfold gridExitStop
  apply hc.measurable.comp
  have hn : Measurable (fun z => ⌈(2:ℝ)^m*(firstExitStop z).val⌉₊) :=
    (measurable_const.mul (measurable_subtype_coe.comp measurable_firstExitStop)).nat_ceil
  exact ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hn).div_const _

theorem measurable_motionPath :
    Measurable (fun p : (ℝ × R3) × (Fin 3 → Noise) => motionPath p.1.1 p.1.2 p.2) := by
  let F (p : (ℝ × R3) × (Fin 3 → C(Time, ℝ))) : SinglePath :=
    ⟨fun a => p.1.2 + Real.sqrt (2*p.1.1) • WithLp.toLp 2 (fun c => p.2 c a), by
      fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ((ℝ × R3) × (Fin 3 → C(Time, ℝ))) × Time =>
      p.1.1.2 + Real.sqrt (2*p.1.1.1) • WithLp.toLp 2 (fun c => p.1.2 c p.2))
    fun_prop
  exact hF.measurable.comp (measurable_fst.prodMk (Measurable.of_eval fun c =>
    SFLean.Full.Defs.Paths.measurable_wienerPath.comp ((measurable_pi_apply c).comp
      measurable_snd)))

theorem continuous_motionPath_parameters (w : Fin 3 → Noise) :
    Continuous (fun p : ℝ × R3 => motionPath p.1 p.2 w) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × R3) × Time =>
    p.1.2 + Real.sqrt (2*p.1.1) • WithLp.toLp 2 (fun c => wienerPath (w c) p.2))
  fun_prop

def observedAt (s : SinglePath → Time) (z : SinglePath) :
    (Time × SinglePath) × SinglePath :=
  ((s z, stoppedPath z (s z)), futurePath z (s z))

def regeneratedAt (u : ℝ) (s : SinglePath → Time)
    (p : SinglePath × (Fin 3 → Noise)) : (Time × SinglePath) × SinglePath :=
  ((s p.1, stoppedPath p.1 (s p.1)),
    motionPath (u*(1-(s p.1).val)) (p.1 (s p.1)) p.2)

theorem measurable_observedAt {s : SinglePath → Time} (hs : Measurable s) :
    Measurable (observedAt s) := by
  exact (hs.prodMk (continuous_stoppedPath.measurable.comp (measurable_id.prodMk hs))).prodMk
    (continuous_futurePath.measurable.comp (measurable_id.prodMk hs))

theorem measurable_regeneratedAt (u : ℝ) {s : SinglePath → Time} (hs : Measurable s) :
    Measurable (regeneratedAt u s) := by
  have he : Measurable (fun z : SinglePath => z (s z)) :=
    (by fun_prop : Continuous (fun p : SinglePath × Time => p.1 p.2)).measurable.comp
      (measurable_id.prodMk hs)
  have ht : Measurable (fun z => u*(1-(s z).val)) :=
    measurable_const.mul (measurable_const.sub (measurable_subtype_coe.comp hs))
  exact ((hs.prodMk (continuous_stoppedPath.measurable.comp
    (measurable_id.prodMk hs))).comp measurable_fst).prodMk
    (measurable_motionPath.comp (((ht.prodMk he).comp measurable_fst).prodMk measurable_snd))

theorem observedAt_tendsto (h : ExitStopApproximationStatement) (z : SinglePath) :
    Tendsto (fun m => observedAt (gridExitStop m) z) atTop
      (𝓝 (observedAt firstExitStop z)) :=
  ((h z).1.prodMk_nhds (h z).2.1).prodMk_nhds (h z).2.2

theorem regeneratedAt_tendsto (h : ExitStopApproximationStatement) (u : ℝ)
    (p : SinglePath × (Fin 3 → Noise)) :
    Tendsto (fun m => regeneratedAt u (gridExitStop m) p) atTop
      (𝓝 (regeneratedAt u firstExitStop p)) := by
  have ht := (h p.1).1
  have he : Tendsto (fun m => p.1 (gridExitStop m p.1)) atTop
      (𝓝 (p.1 (firstExitStop p.1))) := p.1.continuous.continuousAt.tendsto.comp ht
  have hr : Tendsto (fun m => u*(1-(gridExitStop m p.1).val)) atTop
      (𝓝 (u*(1-(firstExitStop p.1).val))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (continuous_subtype_val.continuousAt.tendsto.comp ht))
  exact (ht.prodMk_nhds (h p.1).2.1).prodMk_nhds
    ((continuous_motionPath_parameters p.2).continuousAt.tendsto.comp (hr.prodMk_nhds he))

end SFLean.Full.W.AMM48
