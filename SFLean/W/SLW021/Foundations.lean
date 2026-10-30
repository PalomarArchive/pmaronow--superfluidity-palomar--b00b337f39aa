module

public import SFLean.Full.Slabs.Foundations
public import SFLean.W.PATH005.Geometry
public import SFLean.W.PATH024.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW021
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem FiniteCutMeasureStatement_holds : SFLean.Full.Slabs.FiniteCutMeasureStatement := by
  constructor
  · intro N L a _
    have : IsFiniteMeasure (startLaw N L) := ⟨SFLean.Full.W.PATH024.startLaw_finite N L⟩
    change IsFiniteMeasure (((startLaw N L).map (projectConfiguration N L)).restrict _)
    infer_instance
  · intro N L a Ω x₀ hs
    apply isFiniteMeasure_restrict.mpr
    exact (SFLean.Full.W.PATH005.container_allowed_measure_lt_top N L a Ω hs.2.2.2.1).ne

theorem rawSlab_measurable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (s : Duration) (hs : MeasurableSet G.survival)
    (hb : Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2)) :
    Measurable (rawSlab G s) := by
  have hterm (π : Equiv.Perm (Fin N)) : Measurable (fun c : Config N X × Config N X =>
      ((G.bridge s c.1 (fun i => c.2 (π i))).restrict G.survival).map
        (fun x => ((⟨π, π.bijective⟩ : PermCode N), x))) := by
    have hp : Measurable (fun c : Config N X × Config N X =>
        (c.1, fun i => c.2 (π i))) :=
      measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply (π i)).comp measurable_snd)
    have htag : Measurable (fun x : SlabPath N X =>
        ((⟨π, π.bijective⟩ : PermCode N), x)) := measurable_const.prodMk measurable_id
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [Measure.map_apply htag hE, Measure.restrict_apply (htag hE)]
    exact (Measure.measurable_coe ((htag hE).inter hs)).comp (hb.comp hp)
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [rawSlab, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hE]
  exact (Measurable.tsum fun π => (Measure.measurable_coe hE).comp (hterm π)).const_mul _

theorem RawSlabMeasurableNodeStatement_holds :
    SFLean.Full.Slabs.RawSlabMeasurableNodeStatement := by
  intro hd hb
  constructor
  · intro N L a hs
    have hconf := (hd.1 N L a).1.measurableSet
    have hsurv := (hd.1 N L a).2.measurableSet
    refine ⟨hconf, hsurv, fun s => ?_⟩
    have hm := rawSlab_measurable (torusGas N L a) s hsurv (hb.1 N L a hs s)
    exact ⟨hm, (Measure.measurable_coe MeasurableSet.univ).comp hm⟩
  · intro N L a Ω x₀ hs
    have hconf := (hd.2 N L a Ω hs.2.2.1).1.measurableSet
    have hsurv := (hd.2 N L a Ω hs.2.2.1).2.measurableSet
    refine ⟨hconf, hsurv, fun s => ?_⟩
    have hm := rawSlab_measurable (containerGas N L a Ω x₀) s hsurv (hb.2 N L a Ω x₀ hs s)
    exact ⟨hm, (Measure.measurable_coe MeasurableSet.univ).comp hm⟩

end SFLean.Full.W.SLW021
