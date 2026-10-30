module

public import SFLean.W.MGX019.FreeArea
public import SFLean.Full.Magnetic.AreaInputs
public import SFLean.W.ARW039.ProductBridge

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX019

open SFLean.Full.Defs.Paths SFLean.Full.Area

def coordinatePath (w : Direction 1 → C(Time, ℝ)) : Path :=
  ⟨fun s => WithLp.toLp 2 (fun i => w (0,i) s), by fun_prop⟩

theorem continuous_coordinatePath : Continuous coordinatePath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (Direction 1 → C(Time, ℝ)) × Time =>
    WithLp.toLp 2 (fun i => z.1 (0,i) z.2))
  fun_prop

theorem coordinatePath_law :
    (SFLean.Full.Magnetic.coordinateWiener 1).map coordinatePath = wiener3 := by
  let := SFLean.Full.W.ARW019.noise_probability
  let F : (Direction 1 → Noise) → (Direction 1 → C(Time, ℝ)) :=
    fun ξ d => wienerPath (ξ d)
  have hF : Measurable F := Measurable.of_eval fun d =>
    measurable_wienerPath.comp (measurable_pi_apply d)
  have hmap : (independentNoise 1).map F = SFLean.Full.Magnetic.coordinateWiener 1 := by
    unfold independentNoise F SFLean.Full.Magnetic.coordinateWiener
    rw [Measure.pi_map_pi (fun _ => measurable_wienerPath.aemeasurable)]
    rfl
  rw [← hmap, Measure.map_map continuous_coordinatePath.measurable hF,
    ← SFLean.Full.W.ARW039.noise3Law_expand]
  rw [Measure.map_map (continuous_coordinatePath.measurable.comp hF) (by fun_prop)]
  rfl

theorem coordinatePath_preserving :
    MeasurePreserving coordinatePath (SFLean.Full.Magnetic.coordinateWiener 1) wiener3 :=
  ⟨continuous_coordinatePath.measurable, coordinatePath_law⟩

theorem euclideanArea_one (t : Duration) (X a : R3)
    (w : Direction 1 → C(Time, ℝ)) :
    SFLean.Full.Magnetic.euclideanArea a
      (SFLean.Full.Magnetic.euclideanTrajectory 1 t.val (fun _ => X) w) =
        singleArea a (freePath t X (coordinatePath w)) := by
  unfold SFLean.Full.Magnetic.euclideanArea
  simp only [Fin.sum_univ_one]
  congr 1
  ext s i
  change X i + Real.sqrt (2*t.val) * w (0,i) s =
    Real.sqrt (2*t.val) * w (0,i) s + X i
  ring

theorem N7FreeMomentStatement_holds : SFLean.Full.Magnetic.N7FreeMomentStatement := by
  intro t X a ht
  let τ : Duration := ⟨t, ht⟩
  let A : Path → R3 := fun w => singleArea a (freePath τ X w)
  have heq (w : Direction 1 → C(Time, ℝ)) :
      SFLean.Full.Magnetic.euclideanArea a
        (SFLean.Full.Magnetic.euclideanTrajectory 1 t (fun _ => X) w) =
          A (coordinatePath w) := euclideanArea_one τ X a w
  obtain ⟨hmem, hi, hmean, hsq, hmoment⟩ := free_area_moments τ X a
  dsimp only
  simp_rw [heq]
  have hmem' : MemLp (fun w => A (coordinatePath w)) 2
      (SFLean.Full.Magnetic.coordinateWiener 1) :=
    hmem.comp_measurePreserving coordinatePath_preserving
  rw [← coordinatePath_law] at hi hmean hsq hmoment
  have hi' : Integrable (fun w => A (coordinatePath w))
      (SFLean.Full.Magnetic.coordinateWiener 1) :=
    (integrable_map_measure (g := A) hi.aestronglyMeasurable
      continuous_coordinatePath.measurable.aemeasurable).1 hi
  have hsq' : Integrable (fun w => ‖A (coordinatePath w)‖^2)
      (SFLean.Full.Magnetic.coordinateWiener 1) :=
    (integrable_map_measure (g := fun w => ‖A w‖^2) hsq.aestronglyMeasurable
      continuous_coordinatePath.measurable.aemeasurable).1 hsq
  refine ⟨hmem', hi', ?_, hsq', ?_⟩
  · exact (integral_map continuous_coordinatePath.measurable.aemeasurable
      hi.aestronglyMeasurable).symm.trans hmean
  · exact (integral_map continuous_coordinatePath.measurable.aemeasurable
      hsq.aestronglyMeasurable).symm.trans hmoment

end SFLean.Full.W.MGX019
