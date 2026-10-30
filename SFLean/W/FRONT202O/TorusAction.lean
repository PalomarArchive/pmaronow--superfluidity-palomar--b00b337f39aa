module

public import SFLean.W.FRONT202O.TorusHeat
public import SFLean.W.FRONT202O.TorusKernel
public import SFLean.W.UFK07S.KernelAction
public import SFLean.W.RESID413S.BridgeAction
public import SFLean.Full.Contrib.FRONT202O.TorusAction

@[expose] public section

/-! The torus clause from HFKA06's periodic heat-kernel identity and the core
truncation statement. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.BHYP
open SFLean.Full.Operators (physicalSpace)
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320 SFLean.Full.W.RESID413S

theorem torus_heat_ae (hH : Contrib.HFKA06.PeriodicHeatKernelIdentityStatement)
    (htr : Contrib.FRONT202O.TorusCoreTruncationStatement)
    (L : OAI.HardSphere.Length) (O : Set Point) (hO : IsOpen O) (s : Defs.Paths.Duration)
    (f : physicalSpace (localHilbertForm (.torus L) O : Set (HilbertJet (.torus L) 1))) :
    ∀ᵐ X ∂configLaw (.torus L) 1,
      (localHeat (.torus L) O (s.val / 2) f : Scalar (.torus L) 1) X =
        ∫ Y, Contrib.RESID321.nativeHalfRow (.torus L) O s X Y *
          (f : Scalar (.torus L) 1) Y ∂configLaw (.torus L) 1 := by
  have hs : 0 < s.val / 2 := half_pos s.property
  have hG : IsOpen (flatRegion L O) := flatRegion_isOpen L hO
  let e := torusCarrierEquiv htr L O
  let P := HFKA06.formHeat (Direction 1) L (fun _ => 1) (fun _ => one_pos) (flatRegion L O)
  have hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw (Direction 1) L)
      (periodicFormDomain (Direction 1) L (flatRegion L O))
      (periodicKernel (Direction 1) L (fun _ => 1) (flatRegion L O) (fun _ => 0)) P :=
    fun t ht g h => ⟨HFKA06.kernelPair_zero_integrable (Direction 1) L (fun _ => 1)
      (fun _ => one_pos) (flatRegion L O) hG ⟨t, ht⟩ g h,
      hH (Direction 1) L (fun _ => 1) (fun _ => one_pos) (flatRegion L O) hG t ht g h⟩
  have hrep := UFK07S.represented_kernel_action (fun _ => 1) (fun _ => one_pos)
    (flatRegion L O) hG P hpair (s.val / 2) hs (e f)
  have hheat : localHeat (.torus L) O (s.val / 2) f = e.symm (P (s.val / 2) (e f)) := by
    rw [torusHeat_transport htr L O, LinearIsometryEquiv.symm_apply_apply]
  rw [hheat, torusCarrierEquiv_symm_coe]
  have hmp := projOne_preserving L
  have hf : ∀ᵐ Y ∂configLaw (.torus L) 1,
      (e f : PeriodicL2 (Direction 1) L) (projOne L Y) = (f : Scalar (.torus L) 1) Y := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (torusScalarEquiv_ae L (f : Scalar (.torus L) 1)), repOne_projOne L] with Y h1 h2
    rw [torusCarrierEquiv_coe, h1, h2]
  filter_upwards [torusScalarEquiv_symm_ae L (P (s.val / 2) (e f) :
      PeriodicL2 (Direction 1) L), hmp.quasiMeasurePreserving.ae hrep,
    configLaw_torus_cell L] with X h1 h2 hX
  rw [h1, h2]
  unfold UFK07S.kernelAction
  set K : Periodic (Direction 1) L → ℂ := fun θ => periodicKernel (Direction 1) L
    (fun _ => 1) (flatRegion L O) (fun _ => 0) ⟨s.val / 2, hs⟩ (projOne L X) θ *
      (e f : PeriodicL2 (Direction 1) L) θ with hKdef
  have hK : AEStronglyMeasurable K (periodicLaw (Direction 1) L) := by
    have hm := (HFKA06.measurable_periodicKernel_zero (Direction 1) L (fun _ => 1)
      (fun _ => one_pos) (flatRegion L O) hG ⟨s.val / 2, hs⟩).comp
        ((measurable_const : Measurable fun _ : Periodic (Direction 1) L => projOne L X).prodMk
          measurable_id)
    exact (hm.aestronglyMeasurable).mul (Lp.aestronglyMeasurable _)
  have hI := integral_map (μ := configLaw (.torus L) 1) hmp.measurable.aemeasurable (f := K)
    (by rw [hmp.map_eq]; exact hK)
  rw [hmp.map_eq] at hI
  rw [hI]
  apply integral_congr_ae
  filter_upwards [hf, configLaw_torus_cell L] with Y hY hYc
  rw [hKdef]
  dsimp only
  rw [hY]
  congr 1
  exact torus_kernel_eq L O hO s X Y hX hYc

theorem TorusSmoothCoreBridgeActionStatement_of_periodic
    (hH : Contrib.HFKA06.PeriodicHeatKernelIdentityStatement)
    (htr : Contrib.FRONT202O.TorusCoreTruncationStatement) :
    Contrib.FRONT202O.TorusSmoothCoreBridgeActionStatement := by
  intro L _ O hO _ s f _
  filter_upwards [torus_heat_ae hH htr L O hO s f] with X hX _ hr
  rw [nativeHalfRow_inner, hX]

end SFLean.Full.W.FRONT202O
