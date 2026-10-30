module

public import SFLean.W.RESID412S.Periodic
public import SFLean.Full.Contrib.RESID5.BridgeComposition

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.FRONT09
open SFLean.Full.Thermal.Energy SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.ACAL17 SFLean.Full.Contrib.RESID321

theorem KilledBridgeCompositionStatement_holds :
    SFLean.Full.Contrib.RESID5.KilledBridgeCompositionStatement := by
  intro g hg R hR hp s t x z
  cases g with
  | container U =>
      have hU : IsOpen U := hg
      change (∫⁻ y, killedPointMass (U ∩ R) s x y *
        killedPointMass (U ∩ R) t z y ∂euclideanLaw) =
          killedPointMass (U ∩ R) (addDuration s t) x z
      exact SFLean.Full.W.RESID412S.EuclideanBridgeCompositionStatement_holds
        (U ∩ R) (hU.inter hR) s t x z
  | torus L =>
      calc
        _ = ∫⁻ y, killedKernelMass (.torus L) R s x y *
            killedKernelMass (.torus L) R t y z ∂pointLaw (.torus L) := by
          apply lintegral_congr
          intro y
          rw [SFLean.Full.W.RESID412S.killedKernelMass_torus_symmetric
            L R hR hp t z y]
        _ = _ := SFLean.Full.W.RESID412S.killedKernelMass_torus_composition
          L R hR hp s t x z

end SFLean.Full.W.FRONT09
