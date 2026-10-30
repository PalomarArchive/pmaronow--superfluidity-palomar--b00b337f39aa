module

public import SFLean.W.RESID321.Bridge
public import SFLean.W.PATH008.KernelMeasurable

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID412
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID321
open SFLean.Full.Contrib.ACAL17 SFLean.Full.Defs.Paths

attribute [local irreducible] euclideanBridge killedPointMass killedKernelMass

private def pointPath (p : ContainerPath 1) : C(Time, Point) :=
  ⟨fun t c => p t 0 c, by fun_prop⟩

private theorem continuous_pointPath : Continuous pointPath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ContainerPath 1 × Time => fun c => q.1 q.2 0 c)
  fun_prop

theorem survival_open (R : Set Point) (hR : IsOpen R) :
    IsOpen {p : ContainerPath 1 | ∀ t, (fun c => p t 0 c) ∈ R} := by
  have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) isCompact_univ hR
  convert h.preimage continuous_pointPath using 1
  ext p
  simp [pointPath, mapsTo_univ_iff]

theorem killedPointMass_measurable (R : Set Point) (hR : IsOpen R) (s : Duration) :
    Measurable (fun p : Point × Point => killedPointMass R s p.1 p.2) := by
  have hep : Measurable (fun p : Point × Point =>
      ((fun _ : Fin 1 => WithLp.toLp 2 p.1),
       (fun _ : Fin 1 => WithLp.toLp 2 p.2)) : Point × Point → Start 1 × Start 1) := by
    refine (Measurable.of_eval fun _ => (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp measurable_fst).prodMk ?_
    exact Measurable.of_eval fun _ => (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp measurable_snd
  have hm : Measurable (fun p : Start 1 × Start 1 =>
      euclideanBridge 1 s p.1 p.2 {q | ∀ t, (fun c => q t 0 c) ∈ R}) :=
    (Measure.measurable_coe (survival_open R hR).measurableSet).comp
      (PATH008.EuclideanKernelMeasurableStatement_holds 1 s)
  unfold killedPointMass
  exact hm.comp hep

theorem killedKernelMass_measurable (g : Geometry) (R : Set Point)
    (hR : IsOpen R) (hg : geometryValid g) (s : Duration) :
    Measurable (fun p : Point × Point => killedKernelMass g R s p.1 p.2) := by
  unfold killedKernelMass
  cases g with
  | container U =>
      exact killedPointMass_measurable (U ∩ R) (hg.1.1.inter hR) s
  | torus L =>
      change Measurable (fun p : Point × Point => ∑' k : Fin 3 → ℤ,
        killedPointMass R s p.1 (fun c => p.2 c + L.val * (k c : ℝ)))
      apply Measurable.tsum
      intro k
      have hm : Measurable (fun p : Point × Point =>
          (p.1, fun c => p.2 c + L.val * (k c : ℝ))) :=
        measurable_fst.prodMk (Measurable.of_eval fun c =>
          ((measurable_pi_apply c).comp measurable_snd).add measurable_const)
      exact (killedPointMass_measurable R hR s).comp hm

theorem nativeHalfMass_row_measurable (g : Geometry) (hg : geometryValid g)
    (O : Set Point) (hO : IsOpen O) (s : Duration) (X : Config 1) :
    Measurable (nativeHalfMass g O s X) := by
  unfold nativeHalfMass
  change Measurable (fun Y : Config 1 =>
    killedKernelMass g (nativeRegion g O) (halfTime s) (X 0) (Y 0))
  have hm : Measurable (fun Y : Config 1 => (X 0, Y 0)) :=
    measurable_const.prodMk (measurable_pi_apply 0)
  exact (killedKernelMass_measurable g (nativeRegion g O)
    (RESID321.nativeRegion_isOpen g hO) hg (halfTime s)).comp hm

end SFLean.Full.W.RESID412
