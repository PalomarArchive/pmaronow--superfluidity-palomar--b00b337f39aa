module

public import SFLean.W.FRONT202O.ContainerAction
public import SFLean.W.FRONT202O.TorusAction
public import SFLean.Full.Contrib.FRONT202O.TorusAction
public import SFLean.W.UFK.ZeroIdentification
public import SFLean.W.UFK06S.PeriodicZeroPairing
public import SFLean.W.UFK07S.Close
public import SFLean.W.UFK09.PeriodicZeroSymmetry
public import SFLean.W.UFK10S.PeriodicZeroGrowth
public import SFLean.W.FRONT202O.TorusTruncationProof

@[expose] public section

/-! The exact FRONT08S leaf. The container clause is proved; the torus clause is
reduced to HFKA06's periodic heat-kernel identity and the core truncation. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy

theorem SmoothCoreBridgeActionStatement_of_torus
    (htorus : Contrib.FRONT202O.TorusSmoothCoreBridgeActionStatement) :
    Contrib.FRONT08S.SmoothCoreBridgeActionStatement := by
  intro g hg O hO hfin s f hf
  cases g with
  | torus L => exact htorus L hg O hO hfin s f hf
  | container U =>
    filter_upwards [container_rowAction U hg O hO s f] with X hX _ hr
    exact hX hr

theorem SmoothCoreBridgeActionStatement_of_periodic
    (hH : Contrib.HFKA06.PeriodicHeatKernelIdentityStatement)
    (htr : Contrib.FRONT202O.TorusCoreTruncationStatement) :
    Contrib.FRONT08S.SmoothCoreBridgeActionStatement :=
  SmoothCoreBridgeActionStatement_of_torus (TorusSmoothCoreBridgeActionStatement_of_periodic hH htr)

/-- The exact leaf from HFKA06's periodic heat-kernel identity alone. -/
theorem SmoothCoreBridgeActionStatement_of_periodicHeat
    (hH : Contrib.HFKA06.PeriodicHeatKernelIdentityStatement) :
    Contrib.FRONT08S.SmoothCoreBridgeActionStatement :=
  SmoothCoreBridgeActionStatement_of_periodic hH TorusCoreTruncationStatement_holds

/-- The exact leaf from the three open UFK periodic leaves; the proved UFK
periodic leaves are filled in. -/
theorem SmoothCoreBridgeActionStatement_of_UFK
    (hc : Contrib.UFK.PeriodicZeroContinuityStatement)
    (hl : Contrib.UFK.PeriodicLaplaceLiftStatement)
    (hw : Contrib.UFK.PeriodicLaplaceWeakStatement) :
    Contrib.FRONT08S.SmoothCoreBridgeActionStatement :=
  SmoothCoreBridgeActionStatement_of_periodicHeat
    (UFK.PeriodicHeatKernelIdentityStatement_of_leaves
      UFK06S.PeriodicZeroPairingStatement_holds UFK07S.PeriodicZeroCompositionStatement_holds
      hc UFK09.PeriodicZeroSymmetryStatement_holds UFK10S.PeriodicZeroGrowthStatement_holds
      hl hw)

end SFLean.Full.W.FRONT202O
