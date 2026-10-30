module

public import SFLean.Full.Slabs.Foundations
public import SFLean.W.PATH008.KernelMeasurable
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH024.Geometry

@[expose] public section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW032
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge torusBridge

theorem BridgeFamilyMeasurableStatement_holds :
    SFLean.Full.Slabs.BridgeFamilyMeasurableStatement := by
  constructor
  · intro N L a _ s
    change Measurable (fun c : Configuration N L × Configuration N L =>
      torusBridge N L s (representative N L c.1) (representative N L c.2))
    exact (PATH024.measurable_torusBridge
      PATH008.EuclideanKernelMeasurableStatement_holds N L s).comp
      (((PATH024.measurable_representative N L).comp measurable_fst).prodMk
        ((PATH024.measurable_representative N L).comp measurable_snd))
  · intro N L a Ω x₀ _ s
    change Measurable (fun c : Start N × Start N => euclideanBridge N s c.1 c.2)
    exact PATH008.EuclideanKernelMeasurableStatement_holds N s

theorem measurable_rawSlab {N : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] (G : Gas N X) (s : Duration)
    (hs : MeasurableSet G.survival)
    (hb : Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2)) :
    Measurable (rawSlab G s) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [rawSlab, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ hA, tsum_fintype]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  have ht : Measurable (fun x : SlabPath N X =>
      ((⟨π, π.bijective⟩ : PermCode N), x)) := measurable_const.prodMk measurable_id
  simp only [Measure.map_apply ht hA, Measure.restrict_apply (ht hA)]
  have hp : Measurable (fun c : Config N X × Config N X =>
      (c.1, fun i => c.2 (π i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (π i)).comp measurable_snd)
  exact (Measure.measurable_coe ((ht hA).inter hs)).comp (hb.comp hp)

theorem measurable_kernelMass {N : ℕ} {X : Type}
    [TopologicalSpace X] [MeasurableSpace X] (G : Gas N X) (s : Duration)
    (hs : MeasurableSet G.survival)
    (hb : Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2)) :
    Measurable (kernelMass G s) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (measurable_rawSlab G s hs hb)

theorem RawSlabMeasurableNodeStatement_holds :
    SFLean.Full.Slabs.RawSlabMeasurableNodeStatement := by
  intro hd hb
  constructor
  · intro N L a h
    have hc := (hd.1 N L a).1.measurableSet
    have hs := (hd.1 N L a).2.measurableSet
    refine ⟨hc, hs, fun s => ?_⟩
    exact ⟨measurable_rawSlab _ s hs (hb.1 N L a h s),
      measurable_kernelMass _ s hs (hb.1 N L a h s)⟩
  · intro N L a Ω x₀ h
    have hc := (hd.2 N L a Ω h.2.2.1).1.measurableSet
    have hs := (hd.2 N L a Ω h.2.2.1).2.measurableSet
    refine ⟨hc, hs, fun s => ?_⟩
    exact ⟨measurable_rawSlab _ s hs (hb.2 N L a Ω x₀ h s),
      measurable_kernelMass _ s hs (hb.2 N L a Ω x₀ h s)⟩

theorem RawSlabMeasurableStatement_holds :
    SFLean.Full.Slabs.RawSlabMeasurableStatement :=
  RawSlabMeasurableNodeStatement_holds PATH013.DomainMeasurableStatement_holds
    BridgeFamilyMeasurableStatement_holds

end SFLean.Full.W.SLW032
