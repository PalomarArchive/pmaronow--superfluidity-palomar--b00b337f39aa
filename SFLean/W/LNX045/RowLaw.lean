module

public import SFLean.W.LNX045.Borel
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX045

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_anchor (p : Parameters) (i : Row p) :
    Measurable (fun E : Exposed p => anchor p E i) := by
  let f : Allocation p → Cell := fun L =>
    if h : ∃ v : ActiveCell p, i ∈ (L v).entries then h.choose.val else fun _ => 0
  exact (measurable_allocation_function p f).comp measurable_snd.snd.fst

theorem measurable_cellDistance : Measurable (fun z : Cell × Cell => cellDistance z.1 z.2) :=
  measurable_of_countable _

theorem measurableSet_pass (p : Parameters) (i k : Row p) :
    MeasurableSet {z : Exposed p × (Path × Path) | pass p z.1 i k z.2.1 z.2.2} := by
  have hn : Measurable (fun E : Exposed p => cellDistance (anchor p E i) (anchor p E k)) := by
    simpa only [Function.comp_def] using
      measurable_cellDistance.comp ((measurable_anchor p i).prodMk (measurable_anchor p k))
  have he : {z : Exposed p × (Path × Path) | pass p z.1 i k z.2.1 z.2.2} =
      {z | cellDistance (anchor p z.1 i) (anchor p z.1 k) ≤ 123}ᶜ ∪
        {z | ∀ s : Time, r p < dist (z.2.1 s) (z.2.2 s)} := by
    ext z
    simp only [pass, mem_setOf_eq, mem_union, mem_compl_iff]
    tauto
  rw [he]
  exact (measurableSet_le (hn.comp measurable_fst) measurable_const).compl.union
    (measurableSet_all_avoid measurable_snd.fst measurable_snd.snd (r p))

theorem measurableSet_row_mem (p : Parameters) (i : Row p) :
    MeasurableSet {E : Exposed p | i ∈ rows p E} :=
  (measurableSet_allocation p {L | i ∈ retained p L}).preimage measurable_snd.snd.fst

theorem measurableSet_indexed {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] (A : I → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (j : X → I) (hj : Measurable j) :
    MeasurableSet {x | x ∈ A (j x)} := by
  have he : {x | x ∈ A (j x)} = ⋃ i, (j ⁻¹' {i}) ∩ A i := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => ⟨j x, rfl, h⟩, by rintro ⟨i, hi, h⟩; simpa only [hi] using h⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => ((measurableSet_singleton i).preimage hj).inter (hA i)

theorem measurableSet_sourceChecks (p : Parameters) (i : Row p) :
    MeasurableSet {z : SourceKey p × Path |
      ∀ k ∈ rows p z.1.1, k ≠ i → pass p z.1.1 i k z.2 (z.1.2.2 k)} := by
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  have hp : MeasurableSet {z : SourceKey p × Path |
      pass p z.1.1 i k z.2 (z.1.2.2 k)} := by
    have hother : Measurable (fun z : SourceKey p × Path => z.1.2.2 k) :=
      (measurable_pi_apply k).comp measurable_fst.snd.snd
    have hread : Measurable (fun z : SourceKey p × Path => (z.1.1, (z.2, z.1.2.2 k))) :=
      measurable_fst.fst.prodMk (measurable_snd.prodMk hother)
    convert (measurableSet_pass p i k).preimage hread using 1
    ext z
    rfl
  exact ((measurableSet_row_mem p k).preimage measurable_fst.fst).imp
    ((MeasurableSet.const (k ≠ i)).imp hp)

theorem measurableSet_sourceAllowed (p : Parameters) (i : Row p) :
    MeasurableSet {z : SourceKey p × Path |
      z.2 ∈ permitted p z.1.1 i (z.1.2.1.val i) ∧
      ∀ k ∈ rows p z.1.1, k ≠ i → pass p z.1.1 i k z.2 (z.1.2.2 k)} := by
  have hp : MeasurableSet {z : SourceKey p × Path |
      z.2 ∈ permitted p z.1.1 i (z.1.2.1.val i)} :=
    measurableSet_indexed (fun j => {z : SourceKey p × Path | z.2 ∈ permitted p z.1.1 i j})
      (fun j => (measurableSet_permitted p i j).preimage
        (measurable_fst.fst.prodMk measurable_snd))
      (fun z : SourceKey p × Path => z.1.2.1.val i)
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst.snd.fst))
  exact hp.inter (measurableSet_sourceChecks p i)

theorem sourceRowRaw_restrict (p : Parameters) (i : Row p) (e : SourceKey p) :
    sourceRowRaw p i e = (bridgeMeasure (delta p) (e.1.1.1 i) (e.1.1.2 (e.2.1.val i))).restrict
      {w | w ∈ permitted p e.1 i (e.2.1.val i) ∧
        ∀ k ∈ rows p e.1, k ≠ i → pass p e.1 i k w (e.2.2 k)} := by
  unfold sourceRowRaw rowKernel
  rw [Measure.restrict_restrict]
  · congr 1
    ext w
    simp only [mem_inter_iff, mem_setOf_eq]
    tauto
  · convert (measurableSet_sourceChecks p i).preimage
      ((measurable_const (a := e)).prodMk measurable_id) using 1
    ext w
    rfl

theorem continuous_particle (N : ℕ) (i : Fin N) :
    Continuous (fun x : ConfigurationPath N => particle x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ConfigurationPath N × Time => z.1 z.2 i)
  fun_prop

theorem measurable_bridgeLaw (δ : Duration) :
    Measurable (fun z : R3 × R3 => bridgeLaw δ z.1 z.2) := by
  exact (Measure.measurable_map _ (continuous_particle 1 0).measurable).comp
    ((SFLean.Full.W.PATH008.measurable_normalizedEuclideanBridge 1 δ).comp
      ((Measurable.of_eval fun _ => measurable_fst).prodMk
        (Measurable.of_eval fun _ => measurable_snd)))

theorem bridgeLaw_probability (δ : Duration) (y z : R3) :
    IsProbabilityMeasure (bridgeLaw δ y z) := by
  let : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  let : IsProbabilityMeasure (SFLean.Full.Defs.Paths.independentNoise 1) := by
    unfold SFLean.Full.Defs.Paths.independentNoise
    infer_instance
  let : IsProbabilityMeasure
      (SFLean.Full.Defs.Paths.normalizedEuclideanBridge 1 δ (fun _ => y) (fun _ => z)) := by
    unfold SFLean.Full.Defs.Paths.normalizedEuclideanBridge
    infer_instance
  unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
  infer_instance

theorem measurable_sourceEndpoints (p : Parameters) (i : Row p) :
    Measurable (fun e : SourceKey p => (e.1.1.1 i, e.1.1.2 (e.2.1.val i))) := by
  have heval : Measurable (fun z : (Row p → R3) × Row p => z.1 z.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact ((measurable_pi_apply i).comp measurable_fst.fst.fst).prodMk
    (heval.comp (measurable_fst.fst.snd.prodMk
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd.fst))))

def freeSourceRowKernel (p : Parameters) (i : Row p) : Kernel (SourceKey p) Path :=
  ⟨fun e => bridgeLaw (delta p) (e.1.1.1 i) (e.1.1.2 (e.2.1.val i)), by
    simpa only [Function.comp_def] using
      (measurable_bridgeLaw (delta p)).comp (measurable_sourceEndpoints p i)⟩

theorem freeSourceRowKernel_markov (p : Parameters) (i : Row p) :
    IsMarkovKernel (freeSourceRowKernel p i) := by
  exact ⟨fun e => bridgeLaw_probability (delta p) (e.1.1.1 i) (e.1.1.2 (e.2.1.val i))⟩

theorem measurable_sourceHeatWeight (p : Parameters) (i : Row p) :
    Measurable (fun e : SourceKey p => ENNReal.ofReal
      (SFLean.Full.Defs.Paths.heatDensity (delta p) (e.1.1.2 (e.2.1.val i)-e.1.1.1 i))) := by
  have h : Measurable (fun z : R3 × R3 => ENNReal.ofReal
      (SFLean.Full.Defs.Paths.heatDensity (delta p) (z.2-z.1))) := by
    unfold SFLean.Full.Defs.Paths.heatDensity
    fun_prop
  simpa only [Function.comp_def] using h.comp (measurable_sourceEndpoints p i)

theorem measurable_sourceRowRaw (p : Parameters) (i : Row p) :
    Measurable (sourceRowRaw p i) := by
  let : IsMarkovKernel (freeSourceRowKernel p i) := freeSourceRowKernel_markov p i
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hB : MeasurableSet {z : SourceKey p × Path | z.2 ∈ A ∧
      z.2 ∈ permitted p z.1.1 i (z.1.2.1.val i) ∧
      ∀ k ∈ rows p z.1.1, k ≠ i → pass p z.1.1 i k z.2 (z.1.2.2 k)} :=
    (hA.preimage measurable_snd).inter (measurableSet_sourceAllowed p i)
  have h := (measurable_sourceHeatWeight p i).mul
    (Kernel.measurable_kernel_prodMk_left (κ := freeSourceRowKernel p i) hB)
  convert h using 1
  funext e
  rw [sourceRowRaw_restrict, bridgeMeasure, Measure.restrict_smul, Measure.smul_apply,
    smul_eq_mul, Measure.restrict_apply hA]
  rfl

theorem sourceRowLaw_probability (p : Parameters) (i : Row p) (e : SourceKey p) :
    IsProbabilityMeasure (sourceRowLaw p i e) := by
  unfold sourceRowLaw
  split_ifs with h
  · constructor
    simp only [SFLean.Full.NCRI.normalize, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h.1 h.2
  · infer_instance

theorem measurable_sourceRowLaw (p : Parameters) (i : Row p) :
    Measurable (sourceRowLaw p i) := by
  classical
  have hm := measurable_sourceRowRaw p i
  have hmass := (Measure.measurable_coe MeasurableSet.univ).comp hm
  have hguard : MeasurableSet {e : SourceKey p |
      sourceRowRaw p i e univ ≠ 0 ∧ sourceRowRaw p i e univ ≠ ⊤} :=
    (measurableSet_eq_fun hmass measurable_const).compl.inter
      (measurableSet_eq_fun hmass measurable_const).compl
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have h : Measurable (fun e : SourceKey p =>
      if sourceRowRaw p i e univ ≠ 0 ∧ sourceRowRaw p i e univ ≠ ⊤ then
        (sourceRowRaw p i e univ)⁻¹ * sourceRowRaw p i e A else
        Measure.dirac (ContinuousMap.const Time (0 : R3)) A) :=
    Measurable.ite hguard ((hmass.inv).mul ((Measure.measurable_coe hA).comp hm))
      measurable_const
  convert h using 1
  funext e
  simp only [sourceRowLaw, SFLean.Full.NCRI.normalize, Measure.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

theorem sourceRowKernel_eq_law (p : Parameters) (i : Row p) (e : SourceKey p) :
    sourceRowKernel p i e = sourceRowLaw p i e := by
  have hex : ∃ κ : Kernel (SourceKey p) Path, ∀ e, κ e = sourceRowLaw p i e :=
    ⟨⟨sourceRowLaw p i, measurable_sourceRowLaw p i⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec hex e

theorem sourceRowKernel_markov (p : Parameters) (i : Row p) :
    IsMarkovKernel (sourceRowKernel p i) := by
  constructor
  intro e
  rw [sourceRowKernel_eq_law]
  exact sourceRowLaw_probability p i e

theorem sourceRowDisintegration_initial (p : Parameters) (i : Row p) :
    (∀ e, sourceRowKernel p i e = sourceRowLaw p i e) ∧
      IsMarkovKernel (sourceRowKernel p i) ∧ Measurable (sourceKey p i) :=
  ⟨sourceRowKernel_eq_law p i, sourceRowKernel_markov p i, measurable_sourceKey p i⟩

end SFLean.Full.W.LNX045
