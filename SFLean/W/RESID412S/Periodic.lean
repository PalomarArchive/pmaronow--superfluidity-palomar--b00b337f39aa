module

public import SFLean.W.RESID412S.Euclidean
public import SFLean.W.RESID20.PeriodicWeight

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID412S
open SFLean.Full.Thermal.Energy SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.ACAL17 SFLean.Full.Contrib.RESID321

attribute [local irreducible] euclideanBridge killedPointMass

theorem killedPointMass_latticeShift (L : Length) (R : Set Point) (hR : IsOpen R)
    (hp : ∀ (k : Fin 3 → ℤ) (x : Point), latticeShift L x k ∈ R ↔ x ∈ R)
    (s : Duration) (x y : Point) (k : Fin 3 → ℤ) :
    killedPointMass R s (latticeShift L x k) (latticeShift L y k) =
      killedPointMass R s x y := by
  let B : Set (ContainerPath 1) := {p | ∀ t, (fun c => p t 0 c) ∈ R}
  have hB : MeasurableSet B := (RESID412.survival_open R hR).measurableSet
  unfold killedPointMass
  change euclideanBridge 1 s
    (liftedEndpoint 1 L (fun _ => WithLp.toLp 2 x) (fun _ => k))
    (liftedEndpoint 1 L (fun _ => WithLp.toLp 2 y) (fun _ => k)) B = _
  rw [← RESID20.euclideanBridge_shift,
    Measure.map_apply (RESID20.continuous_shiftPath 1 L (fun _ => k)).measurable hB]
  congr 1
  ext p
  change (∀ t, latticeShift L (fun c => p t 0 c) k ∈ R) ↔
    ∀ t, (fun c => p t 0 c) ∈ R
  exact forall_congr' fun t => hp k _

theorem killedKernelMass_periodic_start (L : Length) (R : Set Point) (hR : IsOpen R)
    (hp : ∀ (k : Fin 3 → ℤ) (x : Point), latticeShift L x k ∈ R ↔ x ∈ R)
    (s : Duration) (x y : Point) (a : Fin 3 → ℤ) :
    killedKernelMass (.torus L) R s (latticeShift L x a) y =
      killedKernelMass (.torus L) R s x y := by
  change (∑' k, killedPointMass R s (latticeShift L x a) (latticeShift L y k)) =
    ∑' k, killedPointMass R s x (latticeShift L y k)
  calc
    _ = ∑' k : Fin 3 → ℤ,
        killedPointMass R s (latticeShift L x a) (latticeShift L y (k + a)) :=
      ((Equiv.addRight a).tsum_eq
        (fun k => killedPointMass R s (latticeShift L x a) (latticeShift L y k))).symm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [← latticeShift_add]
      exact killedPointMass_latticeShift L R hR hp s x (latticeShift L y k) a

theorem killedKernelMass_torus_symmetric (L : Length) (R : Set Point) (hR : IsOpen R)
    (hp : ∀ (k : Fin 3 → ℤ) (x : Point), latticeShift L x k ∈ R ↔ x ∈ R)
    (s : Duration) (x y : Point) :
    killedKernelMass (.torus L) R s x y = killedKernelMass (.torus L) R s y x := by
  change (∑' k, killedPointMass R s x (latticeShift L y k)) =
    ∑' k, killedPointMass R s y (latticeShift L x k)
  calc
    _ = ∑' k : Fin 3 → ℤ, killedPointMass R s y (latticeShift L x (-k)) := by
      apply tsum_congr
      intro k
      rw [killedPointMass_symmetric R hR s x (latticeShift L y k)]
      have h := killedPointMass_latticeShift L R hR hp s (latticeShift L y k) x (-k)
      rw [latticeShift_add, add_neg_cancel, latticeShift_zero] at h
      exact h.symm
    _ = _ := (Equiv.neg (Fin 3 → ℤ)).tsum_eq
      (fun k => killedPointMass R s y (latticeShift L x k))

theorem killedKernelMass_torus_measurable (L : Length) (R : Set Point)
    (hR : IsOpen R) (s : Duration) :
    Measurable (fun p : Point × Point => killedKernelMass (.torus L) R s p.1 p.2) := by
  unfold killedKernelMass
  apply Measurable.tsum
  intro k
  exact (RESID412.killedPointMass_measurable R hR s).comp
    (show Measurable (fun p : Point × Point =>
      (p.1, fun c => p.2 c + L.val * (k c : ℝ))) by fun_prop)

theorem periodic_split_euclidean (L : Length) (R : Set Point) (hR : IsOpen R)
    (s t : Duration) (x z : Point) :
    killedKernelMass (.torus L) R (addDuration s t) x z =
      ∫⁻ y, killedPointMass R s x y * killedKernelMass (.torus L) R t y z
        ∂euclideanLaw := by
  change (∑' k, killedPointMass R (addDuration s t) x (latticeShift L z k)) = _
  have he (k : Fin 3 → ℤ) :
      killedPointMass R (addDuration s t) x (latticeShift L z k) =
      ∫⁻ y, killedPointMass R s x y * killedPointMass R t y (latticeShift L z k)
        ∂euclideanLaw :=
    (killedPointMass_composition R hR s t x (latticeShift L z k)).symm
  simp_rw [he]
  rw [← lintegral_tsum]
  · apply lintegral_congr
    intro y
    change (∑' k, killedPointMass R s x y * killedPointMass R t y (latticeShift L z k)) =
      killedPointMass R s x y * ∑' k, killedPointMass R t y (latticeShift L z k)
    exact ENNReal.tsum_mul_left
  · intro k
    exact (((RESID412.killedPointMass_measurable R hR s).comp
      (measurable_const.prodMk measurable_id)).mul
      ((RESID412.killedPointMass_measurable R hR t).comp
        (measurable_id.prodMk measurable_const))).aemeasurable

theorem killedKernelMass_torus_composition (L : Length) (R : Set Point) (hR : IsOpen R)
    (hp : ∀ (k : Fin 3 → ℤ) (x : Point), latticeShift L x k ∈ R ↔ x ∈ R)
    (s t : Duration) (x z : Point) :
    (∫⁻ y, killedKernelMass (.torus L) R s x y * killedKernelMass (.torus L) R t y z
      ∂pointLaw (.torus L)) = killedKernelMass (.torus L) R (addDuration s t) x z := by
  have hm : Measurable (fun y => killedPointMass R s x y) :=
    (RESID412.killedPointMass_measurable R hR s).comp
      (measurable_const.prodMk measurable_id)
  have ht : Measurable (fun y => killedKernelMass (.torus L) R t y z) :=
    (killedKernelMass_torus_measurable L R hR t).comp
      (measurable_id.prodMk measurable_const)
  symm
  rw [periodic_split_euclidean L R hR s t x z,
    point_lintegral_tiling L
      (fun y => killedPointMass R s x y * killedKernelMass (.torus L) R t y z) (hm.mul ht)]
  simp_rw [killedKernelMass_periodic_start L R hR hp]
  rw [← lintegral_tsum]
  · apply lintegral_congr
    intro y
    change (∑' k, killedPointMass R s x (latticeShift L y k) *
      killedKernelMass (.torus L) R t y z) =
      (∑' k, killedPointMass R s x (latticeShift L y k)) *
        killedKernelMass (.torus L) R t y z
    exact ENNReal.tsum_mul_right
  · intro k
    exact ((hm.comp (show Measurable (fun y => latticeShift L y k) by
      unfold latticeShift; fun_prop)).mul ht).aemeasurable

theorem PeriodicBridgeCompositionStatement_holds :
    SFLean.Full.Contrib.RESID412.PeriodicBridgeCompositionStatement := by
  intro L R hR hp s t x z
  calc
    _ = ∫⁻ y, killedKernelMass (.torus L) R s x y *
        killedKernelMass (.torus L) R t y z ∂pointLaw (.torus L) :=
      lintegral_congr fun y => congrArg (fun a => killedKernelMass (.torus L) R s x y * a)
        (killedKernelMass_torus_symmetric L R hR hp t z y)
    _ = _ := killedKernelMass_torus_composition L R hR hp s t x z

end SFLean.Full.W.RESID412S
