module

public import SFLean.Full.Fix2.LTOR.MassNodes
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.W.F2LTO006
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem measurable_particle :
    Measurable (fun ω : ContainerPath 1 => containerParticlePath 1 ω 0) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ContainerPath 1 × Time => z.1 z.2 0)
  fun_prop

theorem halfBridge_translate (p : SlabParams) (x y d : R3) :
    normalizedHalfBridge p (x+d) (y+d) =
      (normalizedHalfBridge p x y).map
        (MeasurableEquiv.addRight (ContinuousMap.const Time d)) := by
  unfold normalizedHalfBridge normalizedEuclideanBridge
  rw [Measure.map_map measurable_particle (measurable_euclideanPaths _ _ _ _),
    Measure.map_map measurable_particle (measurable_euclideanPaths _ _ _ _),
    Measure.map_map (MeasurableEquiv.addRight _).measurable
      (measurable_particle.comp (measurable_euclideanPaths _ _ _ _))]
  congr 1
  funext ω
  ext s c
  change (x c+d c) + s.val*((y c+d c)-(x c+d c)) +
    Real.sqrt (2*p.t.val)*bridge (ω (0,c)) s =
      (x c + s.val*(y c-x c) + Real.sqrt (2*p.t.val)*bridge (ω (0,c)) s) + d c
  ring

theorem pPlus_project_eq (p : SlabParams) (E : Exposed p) (l : Row p)
    (u v : R3) (h : project (side p) u = project (side p) v) :
    pPlusV2 p E l u = pPlusV2 p E l v := by
  have hd : nearestLift p u (E.1.2 l)-u = nearestLift p v (E.1.2 l)-v := by
    simp only [nearestLift, add_sub_cancel_left]
    congr 1
    funext c
    rw [show (u c : AddCircle (side p).val) = (v c : AddCircle (side p).val)
      from congrFun h c]
  have hn : nearestLift p u (E.1.2 l) = nearestLift p v (E.1.2 l)+(u-v) := by
    calc
      _ = (nearestLift p u (E.1.2 l)-u)+u := by abel
      _ = (nearestLift p v (E.1.2 l)-v)+u := by rw [hd]
      _ = _ := by abel
  have hbr : normalizedHalfBridge p u (nearestLift p u (E.1.2 l)) =
      (normalizedHalfBridge p v (nearestLift p v (E.1.2 l))).map
        (MeasurableEquiv.addRight (ContinuousMap.const Time (u-v))) := by
    convert halfBridge_translate p v (nearestLift p v (E.1.2 l)) (u-v) using 1
    · congr 1 <;> first | exact hn | abel
  unfold pPlusV2
  rw [hd]
  split_ifs
  · rw [hbr]
    rw [(MeasurableEquiv.addRight (ContinuousMap.const Time (u-v))).map_apply]
    congr 1
    ext b
    suffices plusExtension p (b+ContinuousMap.const Time (u-v)) = plusExtension p b by
      simpa only [mem_preimage, mem_setOf_eq, MeasurableEquiv.coe_addRight] using
        (congrArg (plusSuccess p E l) this).to_iff
    ext s c
    change ((b (plusTime s) c + (u c-v c) : ℝ) : AddCircle (side p).val) = _
    simp only [AddCircle.coe_add, AddCircle.coe_sub]
    rw [show (u c : AddCircle (side p).val) = (v c : AddCircle (side p).val)
      from congrFun h c]
    simp [plusExtension, project]
  · rfl

end SFLean.Full.W.F2LTO006
