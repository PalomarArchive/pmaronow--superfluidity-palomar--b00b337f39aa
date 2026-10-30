module

public import SFLean.Full.Contrib.FRONT08S.SmoothAction
public import SFLean.Full.Contrib.RESID413.BridgeEnergy
public import SFLean.W.RESID413S.BridgeAction
public import SFLean.W.FRONT08S.Support

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.FRONT08S
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.FRONT08S SFLean.Full.Contrib.RESID321
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320 SFLean.Full.W.RESID413S

theorem LocalBridgeEnergyRepresentationStatement_of_smooth_core
    (hcore : SmoothCoreBridgeActionStatement) :
    SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement := by
  intro g hg O hO hfinite
  refine ⟨localHeat g O, 0, localHeat_energy_family g O, ?_⟩
  intro s f
  exact local_rowAction_of_core_on_nativeRegion g O hO s
    (localHeat g O (s.val / 2)) (hcore g hg O hO hfinite s) f

/-- The earlier absolute-pairing obligation implies the smooth-core one. -/
theorem SmoothCoreBridgeActionStatement_of_pairing
    (hpair : SFLean.Full.Contrib.RESID413S.NativeBridgeHeatPairingStatement) :
    SmoothCoreBridgeActionStatement := by
  intro g hg O hO hfinite s f _
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g 1
  have hact := SFLean.Full.W.RESID325.action_of_pairing
    (nativeHalfRow g O s) (f : Scalar g 1)
    (localHeat g O (s.val / 2) f : Scalar g 1)
    (fun u => (hpair g hg O hO hfinite s f u).1)
    (fun u => (hpair g hg O hO hfinite s f u).2)
  filter_upwards [hact] with X hX
  intro _ hr
  rw [nativeHalfRow_inner g O s X hr]
  exact hX

end SFLean.Full.W.FRONT08S
