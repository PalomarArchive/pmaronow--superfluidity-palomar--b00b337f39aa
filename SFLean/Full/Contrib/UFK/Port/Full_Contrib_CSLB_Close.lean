module

public import SFLean.Full.Contrib.CSLB.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CSLB

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000


open MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Defs.Paths SFLean.Full.Challenge.V2.Stiffness

theorem P_Contrib_CSLB_slabLaw_of_leaves (hg : _root_.SFLean.Full.Contrib.CSLB.EndpointIntegrationStatement)
    (hb : _root_.SFLean.Full.Contrib.CSLB.BridgeMeasurableStatement) (he : _root_.SFLean.Full.Contrib.CSLB.BridgeEndpointStatement)
    (hk : _root_.SFLean.Full.Contrib.CSLB.KernelMeasurableStatement) (hs : _root_.SFLean.Full.Contrib.CSLB.KernelSymmetryStatement)
    (hc : _root_.SFLean.Full.Contrib.CSLB.MixedConvolutionStatement) (hl : _root_.SFLean.Full.Contrib.CSLB.LoopEndpointStatement)
    (hz : _root_.SFLean.Full.Contrib.CSLB.PartitionBoundsStatement) (hp : _root_.SFLean.Full.Contrib.CSLB.PackingStatement) (hd : _root_.SFLean.Full.Contrib.CSLB.SlabDictionaryStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SlabLawStatement := by
  intro _hFK s hsupply
  obtain ⟨D0, hD0, hpack⟩ := hp s hsupply
  refine ⟨D0, hD0, ?_⟩
  intro q hq
  have hα0 : 2 ≤ s.alpha0 := hsupply.1.1.1.1
  have hα : 0 < q.alpha := by linarith [hq.2.2.1]
  have hr : 0 < q.alpha/_root_.SFLean.Full.Contrib.SUPC.density q := _root_.div_pos hα (_root_.SFLean.Full.Contrib.SUPC.density_pos q hq.2.1 hq.1)
  obtain ⟨hpos, hfinite⟩ := hz q.N (_root_.SFLean.Full.Contrib.SUPC.length q) (q.alpha/_root_.SFLean.Full.Contrib.SUPC.density q) q.shape
    (_root_.SFLean.Full.Challenge.V2.Stiffness.betaOf q.T) hq.2.1 hr hq.1.1 hq.1.2.2.1 hq.1.2.1 (hpack q hq)
  have htime : 2*q.t.val < q.T.val⁻¹ := hq.2.2.2.2.2.2.1
  have hslab : _root_.SFLean.Full.Contrib.SUPC.slab q = _root_.SFLean.Full.Challenge.V2.Stiffness.containerSlab q.N (_root_.SFLean.Full.Contrib.SUPC.length q)
      (q.alpha/_root_.SFLean.Full.Contrib.SUPC.density q) q.shape (_root_.SFLean.Full.Challenge.V2.Stiffness.betaOf q.T) q.t htime := _root_.dite_eq_left htime
  have hends (terminal : _root_.Bool) :
      (_root_.SFLean.Full.Contrib.SUPC.slab q).map (fun x => x (if terminal then _root_.SFLean.Full.Defs.Paths.oneTime else _root_.SFLean.Full.Defs.Paths.zeroTime)) =
        _root_.SFLean.Full.Contrib.SUPC.equilibrium q := by
    rw [hslab]
    exact _root_.SFLean.Full.Contrib.CSLB.slab_endpoint hg hb he hk hs hc hl hd q.N (_root_.SFLean.Full.Contrib.SUPC.length q)
      (q.alpha/_root_.SFLean.Full.Contrib.SUPC.density q) q.shape hq.1.1 (_root_.SFLean.Full.Challenge.V2.Stiffness.betaOf q.T) q.t htime terminal
  have heval : _root_.Measurable (fun x : _root_.SFLean.Full.Defs.Paths.ContainerSample q.N => x.2 _root_.SFLean.Full.Defs.Paths.zeroTime) :=
    (_root_.ContinuousMap.measurable_eval _root_.SFLean.Full.Defs.Paths.zeroTime).comp _root_.measurable_snd
  have heqmass : _root_.SFLean.Full.Contrib.SUPC.equilibrium q _root_.Set.univ = 1 := by
    change ((_root_.SFLean.Full.Defs.Paths.containerBose q.N (_root_.SFLean.Full.Contrib.SUPC.length q)
      (q.alpha/_root_.SFLean.Full.Contrib.SUPC.density q) q.shape (_root_.SFLean.Full.Challenge.V2.Stiffness.betaOf q.T)).map (fun x => x.2 _root_.SFLean.Full.Defs.Paths.zeroTime)) _root_.Set.univ = 1
    rw [_root_.MeasureTheory.Measure.map_apply heval _root_.MeasurableSet.univ, _root_.Set.preimage_univ]
    change (_root_.SFLean.Full.Challenge.V2.Stiffness.Paths.containerPartition q.N (_root_.SFLean.Full.Contrib.SUPC.length q)
      (q.alpha/_root_.SFLean.Full.Contrib.SUPC.density q) q.shape (_root_.SFLean.Full.Challenge.V2.Stiffness.betaOf q.T))⁻¹ *
      _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.containerPartition q.N (_root_.SFLean.Full.Contrib.SUPC.length q) (q.alpha/_root_.SFLean.Full.Contrib.SUPC.density q)
        q.shape (_root_.SFLean.Full.Challenge.V2.Stiffness.betaOf q.T) = 1
    exact _root_.ENNReal.inv_mul_cancel hpos.ne' hfinite
  have hprob : _root_.MeasureTheory.IsProbabilityMeasure (_root_.SFLean.Full.Contrib.SUPC.slab q) := by
    constructor
    have hstart := _root_.congrArg (fun μ : _root_.MeasureTheory.Measure (_root_.SFLean.Full.Defs.Paths.Start q.N) => μ _root_.Set.univ) (hends _root_.Bool.false)
    change ((_root_.SFLean.Full.Contrib.SUPC.slab q).map (fun x => x _root_.SFLean.Full.Defs.Paths.zeroTime)) _root_.Set.univ = _root_.SFLean.Full.Contrib.SUPC.equilibrium q _root_.Set.univ at hstart
    rw [_root_.MeasureTheory.Measure.map_apply (_root_.ContinuousMap.measurable_eval _root_.SFLean.Full.Defs.Paths.zeroTime) _root_.MeasurableSet.univ,
      _root_.Set.preimage_univ, heqmass] at hstart
    exact hstart
  exact ⟨hpos, hfinite, hprob, hends _root_.Bool.false, hends _root_.Bool.true⟩

end SFLean.Full.Contrib.UFK
