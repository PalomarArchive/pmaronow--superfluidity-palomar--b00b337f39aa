module

public import SFLean.W.ARM16.Differentiability
public import SFLean.W.NIX007.CenteredCube
public import SFLean.W.NIX008.EuclideanVolumeTransfer

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

def pointProject (L : OAI.HardSphere.Length) (x : Point) : SFLean.Full.Operators.Torus L :=
  fun c => (x c : AddCircle L.val)

theorem pointProject_measurable (L : OAI.HardSphere.Length) : Measurable (pointProject L) := by
  apply Measurable.of_eval
  intro c
  exact AddCircle.measurable_mk'.comp (measurable_pi_apply c)

theorem pointProject_map (L : OAI.HardSphere.Length) :
    (pointLaw (.torus L)).map (pointProject L) = SFLean.Full.Normal.singleLaw L := by
  let : IsFiniteMeasure (realLaw.restrict (Ico 0 L.val)) := by
    unfold realLaw
    rw [(stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]
    infer_instance
  have he := Measure.pi_map_pi (μ := fun _ : Fin 3 => realLaw.restrict (Ico 0 L.val))
    (fun _ : Fin 3 => (show Measurable (fun x : ℝ => (x : AddCircle L.val)) from
      AddCircle.measurable_mk').aemeasurable)
  exact he

theorem ball_volume_le (L : OAI.HardSphere.Length) {r : ℝ} (hr : 0 < r) (x : Point) :
    (pointLaw (.torus L)) {y | distance (.torus L) y x < 2*r} ≤
      ENNReal.ofReal (36*Real.pi*r^3) := by
  have hb := (SFLean.Full.W.NIX008.EuclideanVolumeTransferStatement_holds
    SFLean.Full.W.NIX007.CenteredCubeStatement_holds).1 L r hr (pointProject L x)
  rw [← pointProject_map] at hb
  rw [Measure.map_apply (pointProject_measurable L)] at hb
  · apply le_trans (measure_mono ?_) hb
    intro y hy
    change distance (.torus L) y x < 3*r
    exact lt_of_lt_of_le hy (by linarith)
  · exact (isOpen_lt (SFLean.Full.W.NIX008.continuous_torusDistance L (pointProject L x))
      continuous_const).measurableSet

theorem ball_integral_le (L : OAI.HardSphere.Length) {r : ℝ} (hr : 0 < r) (x : Point) :
    (∫ y : Point, if distance (.torus L) y x < 2*r then (1 : ℝ) else 0
      ∂pointLaw (.torus L)) ≤ 36*Real.pi*r^3 := by
  let := torus_point_finite L
  have hm : MeasurableSet {y | distance (.torus L) y x < 2*r} :=
    (isOpen_lt ((continuous_distance (.torus L)).comp
      (continuous_id.prodMk continuous_const)) continuous_const).measurableSet
  change (∫ y, {y | distance (.torus L) y x < 2*r}.indicator (fun _ => (1 : ℝ)) y
    ∂pointLaw (.torus L)) ≤ _
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ball_volume_le L hr x)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end SFLean.Full.W.ARM16
