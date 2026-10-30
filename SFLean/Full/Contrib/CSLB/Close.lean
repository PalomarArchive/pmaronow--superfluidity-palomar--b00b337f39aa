module

public import SFLean.Full.Contrib.CSLB.Integration

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CSLB
open SFLean.Full.Defs.Paths SFLean.Full.Challenge.V2.Stiffness

theorem slab_endpoint (hg : EndpointIntegrationStatement)
    (hb : BridgeMeasurableStatement) (he : BridgeEndpointStatement)
    (hk : KernelMeasurableStatement) (hs : KernelSymmetryStatement)
    (hc : MixedConvolutionStatement) (hl : LoopEndpointStatement)
    (hd : SlabDictionaryStatement) (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (β t : Duration) (h : 2*t.val < β.val) (terminal : Bool) :
    (containerSlab N L a Ω β t h).map (fun x => x (if terminal then oneTime else zeroTime)) =
      (SFLean.Full.Defs.Paths.containerBose N L a Ω β).map (fun x => x.2 zeroTime) := by
  have hadd : ASLB.sumTime (twice t) (remainderTime β t h) = β := by
    apply Subtype.ext
    change 2*t.val + (β.val-2*t.val) = β.val
    ring
  rw [hd N L a Ω β t h,
    Measure.map_smul _ (ContinuousMap.measurable_eval _).aemeasurable,
    rawSegment_endpoint hg hb he hk hs hc N L a Ω hΩ (twice t) (remainderTime β t h) terminal,
    hadd]
  have hm : Measurable (fun x : ContainerSample N => x.2 zeroTime) :=
    (ContinuousMap.measurable_eval zeroTime).comp measurable_snd
  rw [SFLean.Full.Defs.Paths.containerBose, Measure.map_smul _ hm.aemeasurable, hl N L a Ω hΩ β]
  rfl

theorem slabLaw_of_leaves (hg : EndpointIntegrationStatement)
    (hb : BridgeMeasurableStatement) (he : BridgeEndpointStatement)
    (hk : KernelMeasurableStatement) (hs : KernelSymmetryStatement)
    (hc : MixedConvolutionStatement) (hl : LoopEndpointStatement)
    (hz : PartitionBoundsStatement) (hp : PackingStatement) (hd : SlabDictionaryStatement) :
    SFLean.Full.Contrib.SUPC.SlabLawStatement := by
  intro _hFK s hsupply
  obtain ⟨D0, hD0, hpack⟩ := hp s hsupply
  refine ⟨D0, hD0, ?_⟩
  intro q hq
  have hα0 : 2 ≤ s.alpha0 := hsupply.1.1.1.1
  have hα : 0 < q.alpha := by linarith [hq.2.2.1]
  have hr : 0 < q.alpha/SUPC.density q := div_pos hα (SUPC.density_pos q hq.2.1 hq.1)
  obtain ⟨hpos, hfinite⟩ := hz q.N (SUPC.length q) (q.alpha/SUPC.density q) q.shape
    (betaOf q.T) hq.2.1 hr hq.1.1 hq.1.2.2.1 hq.1.2.1 (hpack q hq)
  have htime : 2*q.t.val < q.T.val⁻¹ := hq.2.2.2.2.2.2.1
  have hslab : SUPC.slab q = containerSlab q.N (SUPC.length q)
      (q.alpha/SUPC.density q) q.shape (betaOf q.T) q.t htime := dite_eq_left htime
  have hends (terminal : Bool) :
      (SUPC.slab q).map (fun x => x (if terminal then oneTime else zeroTime)) =
        SUPC.equilibrium q := by
    rw [hslab]
    exact slab_endpoint hg hb he hk hs hc hl hd q.N (SUPC.length q)
      (q.alpha/SUPC.density q) q.shape hq.1.1 (betaOf q.T) q.t htime terminal
  have heval : Measurable (fun x : ContainerSample q.N => x.2 zeroTime) :=
    (ContinuousMap.measurable_eval zeroTime).comp measurable_snd
  have heqmass : SUPC.equilibrium q univ = 1 := by
    change ((SFLean.Full.Defs.Paths.containerBose q.N (SUPC.length q)
      (q.alpha/SUPC.density q) q.shape (betaOf q.T)).map (fun x => x.2 zeroTime)) univ = 1
    rw [Measure.map_apply heval MeasurableSet.univ, preimage_univ]
    change (Paths.containerPartition q.N (SUPC.length q)
      (q.alpha/SUPC.density q) q.shape (betaOf q.T))⁻¹ *
      Paths.containerPartition q.N (SUPC.length q) (q.alpha/SUPC.density q)
        q.shape (betaOf q.T) = 1
    exact ENNReal.inv_mul_cancel hpos.ne' hfinite
  have hprob : IsProbabilityMeasure (SUPC.slab q) := by
    constructor
    have hstart := congrArg (fun μ : Measure (Start q.N) => μ univ) (hends false)
    change ((SUPC.slab q).map (fun x => x zeroTime)) univ = SUPC.equilibrium q univ at hstart
    rw [Measure.map_apply (ContinuousMap.measurable_eval zeroTime) MeasurableSet.univ,
      preimage_univ, heqmass] at hstart
    exact hstart
  exact ⟨hpos, hfinite, hprob, hends false, hends true⟩

end SFLean.Full.Contrib.CSLB
