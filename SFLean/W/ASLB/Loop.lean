module

public import SFLean.Full.Contrib.ASLB.Leaves
public import SFLean.W.SLW041.Loops
public import SFLean.W.SLW030.Endpoints
public import SFLean.W.SLW027.EndpointSupport
public import SFLean.W.FOX002.TorusDiagonal

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.ASLB
open SFLean.Full.Contrib.ASLB
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] rawBose rawSlab killedKernel symmetrizedKernel

theorem LoopEndpointStatement_holds : LoopEndpointStatement := by
  intro N L a u
  change (rawBose N L a u).map (fun x => x.2 zeroTime) =
    (torusLebesgue N L).withDensity (fun X => symmetrizedKernel N L a u X X)
  have hm := SLW041.measurable_torus_rawSlab N L a u
  have heval : Measurable (fun x : Sample N L => x.2 zeroTime) :=
    (ContinuousMap.measurable_eval zeroTime).comp measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  have hdiag : Measurable (fun Y : Configuration N L =>
      rawSlab (torusGas N L a) u (Y,Y)) :=
    hm.comp (measurable_id.prodMk measurable_id)
  rw [lintegral_map hf heval, SLW041.torus_raw_loop,
    Measure.lintegral_bind (m := cutMeasure (torusGas N L a))
      (μ := fun Y => rawSlab (torusGas N L a) u (Y,Y))
      (f := fun x : Sample N L => f (x.2 zeroTime)) hdiag.aemeasurable
        (hf.comp heval).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul (torusLebesgue N L)
      (f := fun X : Configuration N L => symmetrizedKernel N L a u X X)
      ((FOX002.symmetrizedKernel_measurable N L a u).comp
        (measurable_id.prodMk measurable_id)) hf]
  change (∫⁻ X in allowed N L a,
    ∫⁻ x, f (x.2 zeroTime) ∂rawSlab (torusGas N L a) u (X,X)
      ∂torusLebesgue N L) = _
  have hint (X : Configuration N L) :
      (∫⁻ x, f (x.2 zeroTime) ∂rawSlab (torusGas N L a) u (X,X)) =
        symmetrizedKernel N L a u X X * f X := by
    have he := SLW030.rawSlab_endpoints (torusGas N L a) u
      (SLW027.torusBridge_endpoints N L u) (X,X)
    calc
      _ = ∫⁻ _, f X ∂rawSlab (torusGas N L a) u (X,X) :=
        lintegral_congr_ae (he.mono fun x hx => congrArg f hx.1)
      _ = _ := by
        rw [lintegral_const]
        change f X * kernelMass (torusGas N L a) u (X,X) = _
        rw [SLW041.torus_kernelMass_eq]
        exact mul_comm _ _
  rw [show (fun X : Configuration N L =>
      ∫⁻ x, f (x.2 zeroTime) ∂rawSlab (torusGas N L a) u (X,X)) =
        (fun X => symmetrizedKernel N L a u X X * f X) from funext hint]
  apply setLIntegral_eq_of_support_subset
  intro X hX
  by_contra hnot
  exact hX (by dsimp only; rw [FOX002.symmetrizedKernel_zero_left N L a u X X hnot,
    zero_mul])

end SFLean.Full.W.ASLB
