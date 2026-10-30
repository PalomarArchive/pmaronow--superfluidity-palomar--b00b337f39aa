module

public import SFLean.Full.Contrib.ARM.Insertion
public import SFLean.W.THW036.Fiber
public import OAI.Analysis.HardSphere.Cutoffs.ThreeTorus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARM15
open SFLean.Full.Thermal.Energy

def projectPoint (L : OAI.HardSphere.Length) (y : Point) : OAI.HardSphere.Torus L :=
  fun c => (y c : AddCircle L.val)

theorem projectPoint_preserving (L : OAI.HardSphere.Length) :
    MeasurePreserving (projectPoint L) (pointLaw (.torus L))
      (MeasureSpace.volume : Measure (OAI.HardSphere.Torus L)) := by
  apply measurePreserving_pi (fun _ : Fin 3 => realLaw.restrict (Ico 0 L.val))
    (fun _ : Fin 3 => (MeasureSpace.volume : Measure (AddCircle L.val)))
    (f := fun _ x => (x : AddCircle L.val))
  intro c
  change MeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
    ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val)) _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using AddCircle.measurePreserving_mk L.val 0

def cutoffBall (L : OAI.HardSphere.Length) (r : ℝ) (x : Point) : Set Point :=
  {y | distance (.torus L) y x < 2*r}

theorem cutoffBall_measurable (L : OAI.HardSphere.Length) (r : ℝ) (x : Point) :
    MeasurableSet (cutoffBall L r x) := by
  exact measurableSet_lt
    ((SFLean.Full.W.THW036.continuous_distance (.torus L)).comp
      (continuous_id.prodMk continuous_const)).measurable measurable_const

theorem distance_symm (g : Geometry) (x y : Point) : distance g x y = distance g y x := by
  cases g with
  | torus L => simp only [distance, OAI.HardSphere.torusDistance, dist_comm]
  | container U =>
    change Real.sqrt (∑ c : Fin 3, (x c - y c)^2) =
      Real.sqrt (∑ c : Fin 3, (y c - x c)^2)
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    ring

theorem cutoffBall_volume_le (L : OAI.HardSphere.Length) {r : ℝ} (hr : 0 < r)
    (x : Point) : (pointLaw (.torus L)).real (cutoffBall L r x) ≤ 64*r^3 := by
  let B := OAI.PeriodicCutoff.box L.val (2*r) (projectPoint L x)
  have hB : MeasurableSet B := OAI.PeriodicCutoff.box_measurable _ _ _
  have hsub : cutoffBall L r x ⊆ projectPoint L ⁻¹' B := by
    intro y hy
    simp only [mem_preimage, B, OAI.PeriodicCutoff.box, mem_univ_pi]
    intro c
    have hs := Finset.single_le_sum (f := fun c : Fin 3 =>
      dist (projectPoint L y c) (projectPoint L x c)^2)
      (fun c _ => sq_nonneg _) (Finset.mem_univ c)
    have hd : Real.sqrt (∑ c : Fin 3,
        dist (projectPoint L y c) (projectPoint L x c)^2) < 2*r := hy
    have hsq := (Real.sqrt_lt (by positivity : 0 ≤ ∑ c : Fin 3,
      dist (projectPoint L y c) (projectPoint L x c)^2) (by positivity : 0 ≤ 2*r)).mp hd
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mp (hs.trans hsq.le)
  calc
    _ ≤ (pointLaw (.torus L)).real (projectPoint L ⁻¹' B) := by
      exact measureReal_mono hsub (by
        rw [(projectPoint_preserving L).measure_preimage hB.nullMeasurableSet]
        exact measure_ne_top _ _)
    _ = (MeasureSpace.volume : Measure (OAI.HardSphere.Torus L)).real B := by
      simp only [measureReal_def]
      rw [(projectPoint_preserving L).measure_preimage hB.nullMeasurableSet]
    _ ≤ (2*(2*r))^3 := OAI.PeriodicCutoff.box_volume_le L.val (by positivity) _
    _ = _ := by ring

end SFLean.Full.W.ARM15
