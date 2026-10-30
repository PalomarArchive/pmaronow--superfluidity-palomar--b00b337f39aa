module

public import SFLean.W.RESID412S.Coordinates
public import SFLean.W.RESID412.Regularity
public import SFLean.W.AMM34.KernelLaws
public import SFLean.W.MGX067.BridgeReversal
public import SFLean.Full.Contrib.RESID412.Composition

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID412S
open SFLean.Full.Thermal.Energy SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.ACAL17

attribute [local irreducible] euclideanBridge killedPointMass

theorem singleton_start (X : Start 1) :
    (fun _ : Fin 1 => WithLp.toLp 2 (fun c => X 0 c)) = X := by
  ext i c
  exact congrArg (fun j => X j c) (Subsingleton.elim 0 i)

theorem killedPointMass_as_bridge (R : Set Point) (s : Duration) (X Y : Start 1) :
    killedPointMass R s (fun c => X 0 c) (fun c => Y 0 c) =
      euclideanBridge 1 s X Y {p | ∀ t, (fun c => p t 0 c) ∈ R} := by
  unfold killedPointMass
  rw [singleton_start, singleton_start]

theorem killedPointMass_symmetric (R : Set Point) (hR : IsOpen R)
    (s : Duration) (x y : Point) :
    killedPointMass R s x y = killedPointMass R s y x := by
  let B : Set (ContainerPath 1) := {p | ∀ t, (fun c => p t 0 c) ∈ R}
  have hB : MeasurableSet B := (RESID412.survival_open R hR).measurableSet
  have hpre : MGX067.reversePath 1 ⁻¹' B = B := by
    ext p
    change (∀ t, (fun c => p (OAI.HardSphere.Wiener.reverseTime t) 0 c) ∈ R) ↔
      ∀ t, (fun c => p t 0 c) ∈ R
    constructor
    · intro h t
      simpa using h (OAI.HardSphere.Wiener.reverseTime t)
    · intro h t
      exact h _
  unfold killedPointMass
  change euclideanBridge 1 s (fun _ => WithLp.toLp 2 x) (fun _ => WithLp.toLp 2 y) B = _
  rw [← MGX067.euclideanBridge_reverse 1 s (fun _ => WithLp.toLp 2 x)
    (fun _ => WithLp.toLp 2 y), Measure.map_apply (MGX067.reversePath 1).measurable hB,
    hpre]

theorem killedPointMass_composition (R : Set Point) (hR : IsOpen R)
    (s t : Duration) (x z : Point) :
    (∫⁻ y, killedPointMass R s x y * killedPointMass R t y z ∂euclideanLaw) =
      killedPointMass R (addDuration s t) x z := by
  let U : Set R3 := {y | (fun c => y c) ∈ R}
  have hU : IsOpen U := hR.preimage (by fun_prop : Continuous (fun y : R3 => fun c => y c))
  have h := AMM34.region_euclidean_split U hU s t
    (fun _ => WithLp.toLp 2 x) (fun _ => WithLp.toLp 2 z)
  rw [← singleton_euclidean_lintegral
    (fun y => killedPointMass R s x y * killedPointMass R t y z)]
  convert h using 1
  · apply lintegral_congr
    intro Y
    rw [show x = (fun c => (WithLp.toLp 2 x) c) from rfl,
      show z = (fun c => (WithLp.toLp 2 z) c) from rfl]
    rw [killedPointMass_as_bridge R s (fun _ => WithLp.toLp 2 x) Y,
      killedPointMass_as_bridge R t Y (fun _ => WithLp.toLp 2 z)]
    rfl
  · unfold killedPointMass
    rfl

theorem EuclideanBridgeCompositionStatement_holds :
    SFLean.Full.Contrib.RESID412.EuclideanBridgeCompositionStatement := by
  intro R hR s t x z
  calc
    _ = ∫⁻ y, killedPointMass R s x y * killedPointMass R t y z ∂euclideanLaw :=
      lintegral_congr fun y => congrArg (fun a => killedPointMass R s x y * a)
        (killedPointMass_symmetric R hR t z y)
    _ = _ := killedPointMass_composition R hR s t x z

end SFLean.Full.W.RESID412S
