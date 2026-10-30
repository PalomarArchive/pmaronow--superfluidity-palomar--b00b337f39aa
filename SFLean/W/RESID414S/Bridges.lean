module

public import SFLean.W.RESID414S.Geometry
public import SFLean.W.RESID310.BridgeProducts

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID414S
open SFLean.Full.Contrib
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

theorem native_product_bridge (a : AMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N) :
    Measure.pi (fun i : Fin a.q.N => Thermal.Slab.freeBridge (SUPT.native a.q).geometry 1
      (kineticCoefficient 3 σ i * t.val) (fun _ => X i) (fun _ => Y i)) =
    Measure.sum (fun k : Sector a.q.N =>
      (mixedEuclideanBridge a.q.N t (colorCoefficients σ) (colorCoefficients_pos σ) X
        (liftedEndpoint a.q.N (SUPT.length a.q) Y k)).map (F2SAN005.splitPaths a.q.N)) := by
  let L := SUPT.length a.q
  let μ (i : Fin a.q.N) (k : Sector 1) :=
    euclideanBridge 1 (RESID310.coordinateDuration σ t i) (fun _ => X i)
      (liftedEndpoint 1 L (fun _ => Y i) k)
  have (i : Fin a.q.N) (k : Sector 1) : IsFiniteMeasure (μ i k) :=
    F2SAN005.euclideanBridge_finite _ _ _ _
  have htime (i : Fin a.q.N) :
      Thermal.Slab.duration (kineticCoefficient 3 σ i * t.val) =
        RESID310.coordinateDuration σ t i := by
    apply Subtype.ext
    have hp : 0 < kineticCoefficient 3 σ i * t.val :=
      mul_pos (colorCoefficients_pos σ i) t.property
    change (if 0 < kineticCoefficient 3 σ i * t.val then
      kineticCoefficient 3 σ i * t.val else 1) = t.val * colorCoefficients σ i
    simp only [hp, ite_true]
    exact mul_comm _ _
  have he (i : Fin a.q.N) :
      Thermal.Slab.freeBridge (SUPT.native a.q).geometry 1
        (kineticCoefficient 3 σ i * t.val) (fun _ => X i) (fun _ => Y i) =
      Measure.sum (μ i) := by
    change Measure.sum _ = _
    rw [htime]
  have (i : Fin a.q.N) : IsFiniteMeasure (Measure.sum (μ i)) := by
    rw [← he]
    exact F2SAN005.freeBridge_finite _ _ _ _ _
  simp_rw [he]
  rw [F2SAN005.pi_sum_finite]
  simp_rw [RESID310.split_mixed_bridge]
  rw [← Measure.sum_comp_equiv (F2SAN005.sectorSingleEquiv a.q.N).symm]
  congr 1
  funext k
  apply congrArg Measure.pi
  funext i
  apply congrArg (euclideanBridge 1 (RESID310.coordinateDuration σ t i) (fun _ => X i))
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

end SFLean.Full.W.RESID414S
