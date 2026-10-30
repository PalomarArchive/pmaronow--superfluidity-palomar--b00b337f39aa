module

public import SFLean.W.RESID321.Bridge
public import SFLean.W.SLW045.BridgeSupport

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID412
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID321
open SFLean.Full.Contrib.ACAL17 SFLean.Full.Defs.Paths

theorem killedPointMass_zero_of_not_start (R : Set Point) (s : Duration)
    (x y : Point) (hx : x ∉ R) : killedPointMass R s x y = 0 := by
  have he := ae_iff.mp (SLW045.euclideanBridge_endpoints 1 s
    (fun _ => WithLp.toLp 2 x) (fun _ => WithLp.toLp 2 y))
  apply measure_mono_null (t := {p | ¬(p zeroTime = (fun _ => WithLp.toLp 2 x) ∧
    p oneTime = (fun _ => WithLp.toLp 2 y))}) _ he
  intro p hp heq
  apply hx
  have h := hp zeroTime
  have h0 := congrFun heq.1 0
  have hc := congrArg (fun z : R3 => fun c => z c) h0
  have hc' : (fun c => p zeroTime 0 c) = x := by simpa using hc
  rw [← hc']
  exact h

theorem killedKernelMass_zero_of_not_start (g : Geometry) (R : Set Point)
    (s : Duration) (x y : Point) (hx : x ∉ physicalRegion g ∩ R) :
    killedKernelMass g R s x y = 0 := by
  cases g with
  | container U =>
      exact killedPointMass_zero_of_not_start (U ∩ R) s x y hx
  | torus L =>
      have hxR : x ∉ R := by simpa [physicalRegion] using hx
      change (∑' k : Fin 3 → ℤ, killedPointMass R s x
        (fun c => y c + L.val * (k c : ℝ))) = 0
      simp only [killedPointMass_zero_of_not_start R s x _ hxR, tsum_zero]

end SFLean.Full.W.RESID412
