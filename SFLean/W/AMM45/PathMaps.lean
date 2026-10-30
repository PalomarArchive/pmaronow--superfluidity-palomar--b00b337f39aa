module

public import SFLean.Full.Thermal.Slab.MarkovNodes
public import OAI.Analysis.HardSphere.Bridges.PrefixMap

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.AMM45

open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

abbrev ScalarPaths := Fin 3 → C(Time, ℝ)

def coordinateLaw : Measure ScalarPaths :=
  Measure.pi fun _ => wiener

def assemble (u : ℝ) (y : R3) (x : ScalarPaths) : SinglePath :=
  ⟨fun t => y + Real.sqrt (2 * u) • WithLp.toLp 2 (fun c => x c t), by fun_prop⟩

@[fun_prop] theorem assemble_joint_continuous (u : ℝ) :
    Continuous (fun p : R3 × ScalarPaths => assemble u p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (R3 × ScalarPaths) × Time =>
    p.1.1 + Real.sqrt (2 * u) • WithLp.toLp 2 (fun c => p.1.2 c p.2))
  fun_prop

@[fun_prop] theorem assemble_continuous (u : ℝ) (y : R3) :
    Continuous (assemble u y) :=
  (assemble_joint_continuous u).comp (continuous_const.prodMk continuous_id)

theorem motion_coordinate (u : ℝ) (y : R3) :
    motion u y = coordinateLaw.map (assemble u y) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have hm : Measurable (fun w : Fin 3 → Noise => fun c => wienerPath (w c)) :=
    Measurable.of_eval fun c => measurable_wienerPath.comp (measurable_pi_apply c)
  unfold coordinateLaw wiener
  rw [← Measure.pi_map_pi (fun _ : Fin 3 => measurable_wienerPath.aemeasurable),
    Measure.map_map (assemble_continuous u y).measurable hm]
  rfl

@[simp] theorem clampTime_value (a : Time) : clampTime a.val = a := by
  apply Subtype.ext
  simp [clampTime, max_eq_right a.property.1, min_eq_right a.property.2]

def recoverTime (a : Time) : C(Time, Time) :=
  if ha : 0 < a.val then
    ⟨fun t => ⟨min t.val a.val / a.val,
      div_nonneg (le_min t.property.1 a.property.1) ha.le,
      (div_le_one ha).mpr (min_le_right _ _)⟩, by fun_prop⟩
  else ContinuousMap.const Time 0

theorem recoverTime_prefix (a t : Time) :
    OAI.HardSphere.Wiener.prefixTime a (recoverTime a t) =
      clampTime (min t.val a.val) := by
  have hmin0 : 0 ≤ min t.val a.val := le_min t.property.1 a.property.1
  have hmin1 : min t.val a.val ≤ 1 := (min_le_right _ _).trans a.property.2
  apply Subtype.ext
  by_cases ha : 0 < a.val
  · change a.val * (recoverTime a t).val = _
    simp only [recoverTime, dite_eq_left ha, ContinuousMap.coe_mk, clampTime,
      max_eq_right hmin0, min_eq_right hmin1]
    exact mul_div_cancel₀ _ (ne_of_gt ha)
  · have ha0 : a.val = 0 := le_antisymm (le_of_not_gt ha) a.property.1
    simp [recoverTime, OAI.HardSphere.Wiener.prefixTime, ha0, clampTime,
      min_eq_right t.property.1]

def coordPrefix (a : Time) (x : ScalarPaths) : ScalarPaths :=
  fun c => OAI.HardSphere.Wiener.prefixMap a (x c)

def coordSuffix (a : Time) (x : ScalarPaths) : ScalarPaths :=
  fun c => OAI.HardSphere.Wiener.suffixMap a (x c)

@[fun_prop] theorem coordPrefix_continuous (a : Time) : Continuous (coordPrefix a) := by
  unfold coordPrefix
  fun_prop

@[fun_prop] theorem coordSuffix_continuous (a : Time) : Continuous (coordSuffix a) := by
  unfold coordSuffix
  fun_prop

def pastAssemble (u : ℝ) (y : R3) (a : Time) (x : ScalarPaths) : SinglePath :=
  (assemble u y x).comp (recoverTime a)

@[fun_prop] theorem pastAssemble_continuous (u : ℝ) (y : R3) (a : Time) :
    Continuous (pastAssemble u y a) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ScalarPaths × Time => assemble u y p.1 (recoverTime a p.2))
  fun_prop

theorem pastAssemble_prefix (u : ℝ) (y : R3) (a : Time) (x : ScalarPaths) :
    pastAssemble u y a (coordPrefix a x) = stoppedPath (assemble u y x) a := by
  ext t c
  change y c + Real.sqrt (2 * u) *
    x c (OAI.HardSphere.Wiener.prefixTime a (recoverTime a t)) = _
  rw [recoverTime_prefix]
  rfl

@[simp] theorem stoppedPath_at_stop (z : SinglePath) (a : Time) :
    stoppedPath z a a = z a := by
  simp [stoppedPath]

theorem futureAssemble_suffix (u : ℝ) (y : R3) (a : Time) (x : ScalarPaths) :
    futurePath (assemble u y x) a =
      assemble u (pastAssemble u y a (coordPrefix a x) a) (coordSuffix a x) := by
  have ht (t : Time) : clampTime (a.val + (1 - a.val) * t.val) =
      OAI.HardSphere.Wiener.suffixTime a t :=
    clampTime_value (OAI.HardSphere.Wiener.suffixTime a t)
  rw [pastAssemble_prefix, stoppedPath_at_stop]
  ext t c
  change y c + Real.sqrt (2 * u) * x c (clampTime (a.val + (1 - a.val) * t.val)) =
    (y c + Real.sqrt (2 * u) * x c a) +
      Real.sqrt (2 * u) * (x c (OAI.HardSphere.Wiener.suffixTime a t) - x c a)
  rw [ht]
  ring

end SFLean.Full.W.AMM45
