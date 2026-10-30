module

public import SFLean.W.CSLB.Kernels
public import SFLean.W.SLW041.Loops
public import SFLean.W.SLW030.Endpoints

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CSLB
open SFLean.Full.Contrib.CSLB
open SFLean.Full.Defs.Paths SFLean.Full.Slabs SFLean.Full.Challenge.V2.Stiffness

attribute [local irreducible] rawContainerBose rawSlab euclideanBridge containerSymmetricKernel

theorem LoopEndpointStatement_holds : LoopEndpointStatement := by
  intro N L a Ω hΩ u
  change (rawContainerBose N L a Ω u).map (fun x => x.2 zeroTime) =
    (configurationLebesgue N).withDensity (fun X => containerSymmetricKernel N L a Ω u X X)
  have hm := SLW041.measurable_container_rawSlab N L a Ω 0 hΩ u
  have heval : Measurable (fun x : ContainerSample N => x.2 zeroTime) :=
    (ContinuousMap.measurable_eval zeroTime).comp measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  have hdiag : Measurable (fun Y : Start N => rawSlab (containerGas N L a Ω 0) u (Y,Y)) :=
    hm.comp (measurable_id.prodMk measurable_id)
  rw [lintegral_map hf heval, SLW041.container_raw_loop N L a Ω 0 hΩ u,
    Measure.lintegral_bind (m := cutMeasure (containerGas N L a Ω 0))
      (μ := fun Y => rawSlab (containerGas N L a Ω 0) u (Y,Y))
      (f := fun x : ContainerSample N => f (x.2 zeroTime)) hdiag.aemeasurable
        (hf.comp heval).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul (configurationLebesgue N)
      (f := fun X : Start N => containerSymmetricKernel N L a Ω u X X)
      ((KernelMeasurableStatement_holds N L a Ω hΩ u).2.comp
        (measurable_id.prodMk measurable_id)) hf]
  change (∫⁻ X in containerAllowed N L a Ω,
    ∫⁻ x, f (x.2 zeroTime) ∂rawSlab (containerGas N L a Ω 0) u (X,X)
      ∂configurationLebesgue N) = _
  have hint (X : Start N) :
      (∫⁻ x, f (x.2 zeroTime) ∂rawSlab (containerGas N L a Ω 0) u (X,X)) =
        containerSymmetricKernel N L a Ω u X X * f X := by
    have he := SLW030.rawSlab_endpoints (containerGas N L a Ω 0) u
      (SLW027.euclideanBridge_endpoints N u) (X,X)
    calc
      _ = ∫⁻ _, f X ∂rawSlab (containerGas N L a Ω 0) u (X,X) :=
        lintegral_congr_ae (he.mono fun x hx => congrArg f hx.1)
      _ = _ := by
        rw [lintegral_const]
        change f X * SFLean.Full.Slabs.kernelMass (containerGas N L a Ω 0) u (X,X) = _
        rw [kernelMass_eq]
        exact mul_comm _ _
  rw [show (fun X : Start N =>
      ∫⁻ x, f (x.2 zeroTime) ∂rawSlab (containerGas N L a Ω 0) u (X,X)) =
        (fun X => containerSymmetricKernel N L a Ω u X X * f X) from funext hint]
  apply setLIntegral_eq_of_support_subset
  intro X hX
  by_contra hnot
  exact hX (by dsimp only; rw [symmetricKernel_zero_left N L a Ω hΩ u X X hnot, zero_mul])

end SFLean.Full.W.CSLB
