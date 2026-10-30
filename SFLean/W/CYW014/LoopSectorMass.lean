module

public import SFLean.Full.Cycles.SectorNodes
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.CYW014

open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem LoopSectorMassStatement_holds :
    SFLean.Full.Cycles.LoopSectorMassStatement := by
  intro hstart hfiber hend hkernel L t k
  have hpath : Continuous (fun x : ContainerPath 1 =>
      particlePath 1 L (projectedPath 1 L x) 0) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath 1 × Time => project L (p.1 p.2 0))
    unfold project
    fun_prop
  have hpair : Measurable (fun X : Start 1 =>
      (X, liftedEndpoint 1 L X (fun _ => k))) :=
    (continuous_id.prodMk
      (continuous_pi (fun i => (continuous_apply i).add continuous_const))).measurable
  have hbridge : Measurable (fun X : Start 1 =>
      euclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k))) :=
    Measurable.comp
      (g := fun p : Start 1 × Start 1 => euclideanBridge 1 t p.1 p.2)
      (f := fun X : Start 1 => (X, liftedEndpoint 1 L X (fun _ => k)))
      (hkernel 1 t) hpair
  have hsector : Measurable (fun X : Start 1 =>
      (euclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k))).map
        (fun x => particlePath 1 L (projectedPath 1 L x) 0)) :=
    (Measure.measurable_map _ hpath.measurable).comp hbridge
  unfold loopSector
  rw [Measure.bind_apply MeasurableSet.univ hsector.aemeasurable]
  simp_rw [hfiber hend L t k]
  rw [lintegral_const, hstart L, mul_comm]
  exact (ENNReal.ofReal_mul (pow_nonneg L.property.le 3)).symm

end SFLean.Full.W.CYW014
