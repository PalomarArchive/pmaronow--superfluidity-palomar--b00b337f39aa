module

public import SFLean.Full.Normal.GeometryNodes
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.NIX008

open SFLean.Full.Operators SFLean.Full.Normal

def euclideanLaw : Measure R3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar

theorem euclideanLaw_eq : euclideanLaw = (MeasureTheory.volume : Measure R3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume

theorem continuous_torusDistance (L : Length) (x : Torus L) :
    Continuous (fun y => torusDistance L y x) := by
  unfold torusDistance
  fun_prop

theorem radial_measure_le (h : CenteredCubeStatement) (L : Length) (x : Torus L)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (singleLaw L) {y | torusDistance L y x ∈ s} ≤
      euclideanLaw {z : R3 | ‖z‖ ∈ s} := by
  have ht : MeasurableSet {y | torusDistance L y x ∈ s} :=
    hs.preimage (continuous_torusDistance L x).measurable
  rw [← (h L x).1.measure_preimage ht.nullMeasurableSet, centeredLaw,
    Measure.restrict_apply (ht.preimage (h L x).1.measurable)]
  apply measure_mono
  rintro z ⟨hz, hcube⟩
  change torusDistance L (centeredProject L x z) x ∈ s at hz
  change ‖z‖ ∈ s
  rwa [(h L x).2 z hcube] at hz

theorem euclidean_ball_volume (r : ℝ) (hr : 0 ≤ r) :
    euclideanLaw (Metric.ball (0 : R3) r) =
      ENNReal.ofReal ((4 * Real.pi / 3) * r ^ 3) := by
  rw [euclideanLaw_eq, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1
  ring

theorem euclidean_closedBall_volume (r : ℝ) (hr : 0 ≤ r) :
    euclideanLaw (Metric.closedBall (0 : R3) r) =
      ENNReal.ofReal ((4 * Real.pi / 3) * r ^ 3) := by
  rw [euclideanLaw_eq, EuclideanSpace.volume_closedBall_fin_three,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1
  ring

theorem euclidean_shell_volume (a : ℝ) (ha : 0 < a) :
    euclideanLaw {z : R3 | 2 * a < ‖z‖ ∧ ‖z‖ < 3 * a} =
      ENNReal.ofReal ((76 * Real.pi / 3) * a ^ 3) := by
  have hset : {z : R3 | 2 * a < ‖z‖ ∧ ‖z‖ < 3 * a} =
      Metric.ball (0 : R3) (3 * a) \ Metric.closedBall (0 : R3) (2 * a) := by
    ext z
    simp only [mem_ofPred_eq, mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
      dist_zero_right, not_le]
    exact and_comm
  have hfinite : euclideanLaw (Metric.closedBall (0 : R3) (2 * a)) ≠ ⊤ := by
    rw [euclidean_closedBall_volume (2 * a) (by positivity)]
    exact ENNReal.ofReal_ne_top
  rw [hset, measure_sdiff (Metric.closedBall_subset_ball (by linarith))
    measurableSet_closedBall.nullMeasurableSet hfinite,
    euclidean_ball_volume (3 * a) (by positivity),
    euclidean_closedBall_volume (2 * a) (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  ring

theorem EuclideanVolumeTransferStatement_holds :
    SFLean.Full.Normal.EuclideanVolumeTransferStatement := by
  intro h
  constructor
  · intro L a ha x
    calc
      (singleLaw L) {y | torusDistance L y x < 3 * a} ≤
          euclideanLaw {z : R3 | ‖z‖ < 3 * a} :=
        radial_measure_le h L x (Iio (3 * a)) measurableSet_Iio
      _ = ENNReal.ofReal (36 * Real.pi * a ^ 3) := by
        rw [show {z : R3 | ‖z‖ < 3 * a} = Metric.ball (0 : R3) (3 * a) by
          ext z
          simp, euclidean_ball_volume (3 * a) (by positivity)]
        congr 1
        ring
  · intro L a ha x
    exact (radial_measure_le h L x (Ioo (2 * a) (3 * a)) measurableSet_Ioo).trans_eq
      (euclidean_shell_volume a ha)

end SFLean.Full.W.NIX008
