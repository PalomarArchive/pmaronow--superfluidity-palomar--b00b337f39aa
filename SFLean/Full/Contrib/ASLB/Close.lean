module

public import SFLean.Full.Contrib.ASLB.Integration
public import SFLean.Full.Winding.KernelNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.ASLB
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Defs.Paths

theorem slab_endpoint (hb : BridgeMeasurableStatement) (he : BridgeEndpointStatement)
    (hk : KernelMeasurableStatement) (hs : KernelSymmetryStatement)
    (hc : MixedConvolutionStatement) (hl : LoopEndpointStatement)
    (hd : SlabDictionaryStatement) (N : ℕ) (L : Length) (a : ℝ) (β t : Duration)
    (h : 2*t.val < β.val)
    (_hZ : 0 < SFLean.Full.Defs.Paths.partition N L a β ∧
      SFLean.Full.Defs.Paths.partition N L a β ≠ ⊤) (terminal : Bool) :
    (torusSlab N L a β t h).map (fun x => x (if terminal then oneTime else zeroTime)) =
      (SFLean.Full.Defs.Paths.bose N L a β).map (fun x => x.2 zeroTime) := by
  have hadd : sumTime (twice t) (remainderTime β t h) = β := by
    apply Subtype.ext
    change 2*t.val + (β.val-2*t.val) = β.val
    ring
  rw [hd N L a β t h,
    Measure.map_smul _ (ContinuousMap.measurable_eval _).aemeasurable,
    rawSegment_endpoint hb he hk hs hc N L a (twice t) (remainderTime β t h) terminal, hadd]
  have hm : Measurable (fun x : Sample N L => x.2 zeroTime) :=
    (ContinuousMap.measurable_eval zeroTime).comp measurable_snd
  rw [SFLean.Full.Defs.Paths.bose, Measure.map_smul _ hm.aemeasurable, hl N L a β]
  rfl

theorem slabLaw_of_leaves (hb : BridgeMeasurableStatement) (he : BridgeEndpointStatement)
    (hk : KernelMeasurableStatement) (hs : KernelSymmetryStatement)
    (hc : MixedConvolutionStatement) (hl : LoopEndpointStatement)
    (hz : PartitionBoundsStatement) (hp : PackingStatement) (hd : SlabDictionaryStatement) :
    SFLean.Full.Contrib.SUPT.SlabLawStatement := by
  intro _hFK _hTrace s hsupply
  obtain ⟨D0, hD0, hpack⟩ := hp s hsupply
  refine ⟨D0, hD0, ?_⟩
  intro q hq
  have hα0 : 2 ≤ s.alpha0 := hsupply.1.1.1
  have hα : 0 < q.alpha := by linarith [hq.2.2.1]
  have hr : 0 < q.alpha/SUPT.density q :=
    div_pos hα (SUPT.density_pos q hq.2.1)
  obtain ⟨hpos, hfinite⟩ := hz q.N (SUPT.length q) (q.alpha/SUPT.density q)
    (betaOf q.T) hr (hpack q hq)
  have htime : 2*q.t.val < q.T.val⁻¹ := hq.2.2.2.2.2.2.1
  have hslab : SUPT.slab q = torusSlab q.N (SUPT.length q)
      (q.alpha/SUPT.density q) (betaOf q.T) q.t htime := dite_eq_left htime
  have hends (terminal : Bool) :
      (SUPT.slab q).map (fun x => x (if terminal then oneTime else zeroTime)) =
        SUPT.equilibrium q := by
    rw [hslab]
    exact slab_endpoint hb he hk hs hc hl hd q.N (SUPT.length q)
      (q.alpha/SUPT.density q) (betaOf q.T) q.t htime ⟨hpos, hfinite⟩ terminal
  have hmeval : Measurable (fun x : Sample q.N (SUPT.length q) => x.2 zeroTime) :=
    (ContinuousMap.measurable_eval zeroTime).comp measurable_snd
  have heqmass : SUPT.equilibrium q univ = 1 := by
    let : IsProbabilityMeasure (SFLean.Full.Defs.Paths.bose q.N (SUPT.length q)
        (q.alpha/SUPT.density q) (betaOf q.T)) :=
      SFLean.Full.Winding.bose_probability q.N (SUPT.length q) (q.alpha/SUPT.density q)
        (betaOf q.T) hpos.ne' hfinite
    change ((SFLean.Full.Defs.Paths.bose q.N (SUPT.length q)
      (q.alpha/SUPT.density q) (betaOf q.T)).map (fun x => x.2 zeroTime)) univ = 1
    rw [Measure.map_apply hmeval MeasurableSet.univ, preimage_univ, measure_univ]
  have hprob : IsProbabilityMeasure (SUPT.slab q) := by
    constructor
    have hstart := congrArg (fun μ : Measure (Configuration q.N (SUPT.length q)) => μ univ)
      (hends false)
    change ((SUPT.slab q).map (fun x => x zeroTime)) univ = SUPT.equilibrium q univ at hstart
    rw [Measure.map_apply (ContinuousMap.measurable_eval zeroTime) MeasurableSet.univ,
      preimage_univ, heqmass] at hstart
    exact hstart
  exact ⟨hpos, hfinite, hprob, hends false, hends true⟩

end SFLean.Full.Contrib.ASLB
