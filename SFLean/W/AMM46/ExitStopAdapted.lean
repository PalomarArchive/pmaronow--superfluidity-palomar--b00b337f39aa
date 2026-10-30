module

public import SFLean.Full.Thermal.Slab.MarkovNodes
public import SFLean.W.F2SAN005.ExitMeasurable

@[expose] public section

/-! The capped first unit-ball exit is measurable and determined by the stopped past. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory

namespace SFLean.Full.W.AMM46

open SFLean.Full.Defs.Paths (Time)
open SFLean.Full.Thermal.Slab
open SFLean.Full.W.F2SAN005

theorem measurable_firstExitStop : Measurable firstExitStop := by
  have hc : Continuous clampTime := by unfold clampTime; fun_prop
  exact hc.measurable.comp ((measurable_exitTime 1).min measurable_const)

theorem exitTime_one_eq_exitStep (z : SinglePath) :
    exitTime z 1 = exitStep (z, 0) := by
  have h0 : clampTime 0 = (0 : Time) := by
    apply Subtype.ext
    norm_num [clampTime]
  simp [exitTime, exitStep, exitStepSet, h0]

theorem stoppedPath_apply_of_le (z : SinglePath) (a u : Time) (hu : u ≤ a) :
    stoppedPath z a u = z u := by
  change z (clampTime (min u.val a.val)) = z u
  rw [min_eq_left (show u.val ≤ a.val from hu), clampTime_eq]

theorem firstExitStop_val (z : SinglePath) :
    (firstExitStop z).val = min (exitTime z 1) (1 / 2) := by
  change min 1 (max 0 (min (exitTime z 1) (1 / 2))) = _
  have hlo : 0 ≤ min (exitTime z 1) (1 / 2 : ℝ) :=
    le_min (exitTime_mem_time z 1).1 (by norm_num)
  have hhi : min (exitTime z 1) (1 / 2 : ℝ) ≤ 1 :=
    (min_le_right _ _).trans (by norm_num)
  rw [max_eq_right hlo, min_eq_right hhi]

theorem firstExitStop_le_half (z : SinglePath) :
    (firstExitStop z).val ≤ (1 / 2 : ℝ) := by
  rw [firstExitStop_val]
  exact min_le_right _ _

theorem firstExitStop_le_iff (z : SinglePath) (a : Time) (ha : a.val < 1 / 2) :
    firstExitStop z ≤ a ↔ exitTime z 1 ≤ a.val := by
  change (firstExitStop z).val ≤ a.val ↔ _
  rw [firstExitStop_val, min_le_iff]
  simp only [not_le.mpr ha, or_false]

theorem exitTime_one_le_iff (z : SinglePath) (a : Time) (ha : a.val < 1 / 2) :
    exitTime z 1 ≤ a.val ↔ ∃ b : Time, b ≤ a ∧ 1 ≤ ‖z b - z 0‖ := by
  rw [exitTime_one_eq_exitStep, exitStep_le_iff _ _ (ha.trans (by norm_num))]
  constructor
  · rintro ⟨b, _, hba, hn⟩
    let t : Time := ⟨b.val, b.property.1, b.property.2.trans (by norm_num)⟩
    refine ⟨t, hba, ?_⟩
    have ht : clampTime b.val = t := clampTime_eq t
    simpa only [ht] using hn
  · rintro ⟨b, hba, hn⟩
    refine ⟨⟨b.val, b.property.1, (show b.val ≤ a.val from hba).trans ha.le⟩,
      b.property.1, hba, ?_⟩
    simpa only [clampTime_eq b] using hn

theorem firstExitStop_stopped_le_iff (z : SinglePath) (a : Time) :
    firstExitStop (stoppedPath z a) ≤ a ↔ firstExitStop z ≤ a := by
  by_cases ha : (1 / 2 : ℝ) ≤ a.val
  · exact iff_of_true ((firstExitStop_le_half _).trans ha)
      ((firstExitStop_le_half _).trans ha)
  · have ha' : a.val < 1 / 2 := lt_of_not_ge ha
    rw [firstExitStop_le_iff (stoppedPath z a) a ha',
      firstExitStop_le_iff z a ha', exitTime_one_le_iff (stoppedPath z a) a ha',
      exitTime_one_le_iff z a ha']
    have h0 : stoppedPath z a 0 = z 0 :=
      stoppedPath_apply_of_le z a 0 (by exact a.property.1)
    constructor <;> rintro ⟨b, hba, hn⟩ <;> refine ⟨b, hba, ?_⟩
    · simpa only [stoppedPath_apply_of_le z a b hba, h0] using hn
    · simpa only [stoppedPath_apply_of_le z a b hba, h0] using hn

theorem measurableSet_firstExitStop_le_past (a : Time) :
    @MeasurableSet SinglePath (pastInfo a) {z | firstExitStop z ≤ a} := by
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨{z | firstExitStop z ≤ a},
    measurableSet_le measurable_firstExitStop measurable_const, ?_⟩
  ext z
  exact firstExitStop_stopped_le_iff z a

theorem ExitStopAdaptedStatement_holds :
    SFLean.Full.Thermal.Slab.ExitStopAdaptedStatement :=
  ⟨measurable_firstExitStop, measurableSet_firstExitStop_le_past⟩

end SFLean.Full.W.AMM46
