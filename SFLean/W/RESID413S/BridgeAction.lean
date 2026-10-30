module

public import SFLean.Full.Contrib.RESID413S.Pairing
public import SFLean.W.RESID413.BridgeEnergy
public import SFLean.W.RESID321.Bridge
public import SFLean.W.RESID325.Pairing

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID413S
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID321 SFLean.Full.Contrib.RESID413S
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320

theorem nativeHalfRow_star (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (X Y : Config 1) :
    star (nativeHalfRow g O s X Y) = nativeHalfRow g O s X Y := by
  rw [SFLean.Full.W.RESID321.nativeHalfRow_eq]
  exact Complex.conj_ofReal _

theorem nativeHalfRow_inner (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (X : Config 1)
    (hr : MemLp (nativeHalfRow g O s X) 2 (configLaw g 1))
    (v : Scalar g 1) :
    inner ℂ (hr.toLp (nativeHalfRow g O s X)) v =
      ∫ Y, nativeHalfRow g O s X Y * v Y ∂configLaw g 1 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hr.coeFn_toLp] with Y hY
  simp only [RCLike.inner_apply, hY, starRingEnd_apply, nativeHalfRow_star, mul_comm]

theorem nativeHalfRow_mul_integrable (g : Geometry) (O : Set Point)
    (s : SFLean.Full.Defs.Paths.Duration) (X : Config 1)
    (hr : MemLp (nativeHalfRow g O s X) 2 (configLaw g 1))
    (v : Scalar g 1) :
    Integrable (fun Y => nativeHalfRow g O s X Y * v Y) (configLaw g 1) := by
  apply (L2.integrable_inner (hr.toLp (nativeHalfRow g O s X)) v).congr
  filter_upwards [hr.coeFn_toLp] with Y hY
  simp only [RCLike.inner_apply, hY, starRingEnd_apply, nativeHalfRow_star, mul_comm]

theorem LocalBridgeEnergyRepresentationStatement_of_pairing
    (hpair : NativeBridgeHeatPairingStatement) :
    SFLean.Full.Contrib.RESID413.LocalBridgeEnergyRepresentationStatement := by
  intro g hg O hO hfinite
  refine ⟨localHeat g O, 0, localHeat_energy_family g O, ?_⟩
  intro s f
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g 1
  have hact := SFLean.Full.W.RESID325.action_of_pairing
    (nativeHalfRow g O s) (f : Scalar g 1)
    (localHeat g O (s.val / 2) f : Scalar g 1)
    (fun u => (hpair g hg O hO hfinite s f u).1)
    (fun u => (hpair g hg O hO hfinite s f u).2)
  filter_upwards [hact] with X hX
  intro hr
  rw [nativeHalfRow_inner g O s X hr]
  exact hX

theorem LocalBridgeWeakActionStatement_of_pairing
    (hpair : NativeBridgeHeatPairingStatement) :
    SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement :=
  SFLean.Full.W.RESID413.LocalBridgeWeakActionStatement_of_energy_representation
    (LocalBridgeEnergyRepresentationStatement_of_pairing hpair)

end SFLean.Full.W.RESID413S
