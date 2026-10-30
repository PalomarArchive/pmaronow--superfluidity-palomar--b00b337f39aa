module

public import SFLean.Full.Contrib.CSLB.Common

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CSLB
open SFLean.Full.Defs.Paths SFLean.Full.Challenge.V2.Stiffness

attribute [local irreducible] containerKernel containerSymmetricKernel killedKernel symmetrizedKernel

theorem mixedConvolution_of_common (hg : PermutationConvolutionStatement)
    (hk : KernelMeasurableStatement) (hc : LabelledConvolutionStatement) :
    MixedConvolutionStatement := by
  intro N L a Ω hΩ u v X Z
  unfold containerSymmetricKernel
  exact hg (Start N) (configurationLebesgue N) (Equiv.Perm (Fin N))
    (fun π Y i => Y (π i)) (N.factorial : ℝ≥0∞)⁻¹
    (containerKernel N L a Ω u) (containerKernel N L a Ω v)
    (containerKernel N L a Ω (ASLB.sumTime u v))
    (hk N L a Ω hΩ u).1 (hk N L a Ω hΩ v).1 (hc N L a Ω hΩ u v) X Z

/-- The torus permutation step is a specialization of the identical general lemma. -/
theorem torus_mixedConvolution_of_common (hg : PermutationConvolutionStatement)
    (hk : ASLB.KernelMeasurableStatement) (hc : ASLB.LabelledConvolutionStatement) :
    ASLB.MixedConvolutionStatement := by
  intro N L a u v X Z
  unfold symmetrizedKernel
  exact hg (Configuration N L) (torusLebesgue N L) (Equiv.Perm (Fin N))
    (fun π Y i => Y (π i)) (N.factorial : ℝ≥0∞)⁻¹
    (killedKernel N L a u) (killedKernel N L a v)
    (killedKernel N L a (ASLB.sumTime u v))
    (hk N L a u).1 (hk N L a v).1 (hc N L a u v) X Z

theorem rawSegment_endpoint (hg : EndpointIntegrationStatement)
    (hb : BridgeMeasurableStatement) (he : BridgeEndpointStatement)
    (hk : KernelMeasurableStatement) (hs : KernelSymmetryStatement)
    (hc : MixedConvolutionStatement) (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (u v : Duration) (terminal : Bool) :
    (rawSegment N L a Ω u v).map (fun x => x (if terminal then oneTime else zeroTime)) =
      diagonalMeasure N L a Ω (ASLB.sumTime u v) := by
  let : SFinite (configurationLebesgue N) := SFLean.Full.W.SLW028.sFinite_configurationLebesgue N
  apply hg (Start N) (ContainerPath N) (configurationLebesgue N)
    (fun i x => x (if i then oneTime else zeroTime))
    (survivingBridge N L a Ω u) (containerKernel N L a Ω u)
    (containerSymmetricKernel N L a Ω v)
    (fun X => containerSymmetricKernel N L a Ω (ASLB.sumTime u v) X X)
    (fun i => ContinuousMap.measurable_eval _) (hb N L a Ω hΩ u)
    (hk N L a Ω hΩ u).1 (hk N L a Ω hΩ v).2
    ((hk N L a Ω hΩ (ASLB.sumTime u v)).2.comp (measurable_id.prodMk measurable_id))
    (he N L a Ω u) ?_ (fun X Y => (hs N L a Ω hΩ u X Y).1)
    (fun X Y => (hs N L a Ω hΩ v X Y).2) (fun X => hc N L a Ω hΩ u v X X) terminal
  intro X Y
  simp only [survivingBridge, containerKernel_eq, Measure.restrict_apply_univ]

/-- This also recovers ASLB's endpoint integration on its literal quotient paths. -/
theorem torus_rawSegment_endpoint_of_common (hg : EndpointIntegrationStatement)
    (hb : ASLB.BridgeMeasurableStatement) (he : ASLB.BridgeEndpointStatement)
    (hk : ASLB.KernelMeasurableStatement) (hs : ASLB.KernelSymmetryStatement)
    (hc : ASLB.MixedConvolutionStatement) (N : ℕ) (L : Length) (a : ℝ)
    (u v : Duration) (terminal : Bool) :
    (ASLB.rawSegment N L a u v).map (fun x => x (if terminal then oneTime else zeroTime)) =
      ASLB.diagonalMeasure N L a (ASLB.sumTime u v) := by
  let : SFinite (torusLebesgue N L) := SFLean.Full.W.SLW028.sFinite_torusLebesgue N L
  apply hg (Configuration N L) (ConfigurationPath N L) (torusLebesgue N L)
    (fun i x => x (if i then oneTime else zeroTime))
    (ASLB.survivingBridge N L a u) (killedKernel N L a u) (symmetrizedKernel N L a v)
    (fun X => symmetrizedKernel N L a (ASLB.sumTime u v) X X)
    (fun i => ContinuousMap.measurable_eval _) (hb N L a u)
    (hk N L a u).1 (hk N L a v).2
    ((hk N L a (ASLB.sumTime u v)).2.comp (measurable_id.prodMk measurable_id))
    (he N L a u) ?_ (fun X Y => (hs N L a u X Y).1)
    (fun X Y => (hs N L a v X Y).2) (fun X => hc N L a u v X X) terminal
  intro X Y
  simp only [ASLB.survivingBridge, ASLB.bridgeMeasure, killedKernel, Measure.restrict_apply_univ]
  rfl

end SFLean.Full.Contrib.CSLB
