module

public import SFLean.Full.Fix2.LTOR.MassNodes
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO005
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem labelList_countable (p : SlabParams) : Countable (LabelList p) :=
  Function.Injective.countable (f := LabelList.entries) (by
    intro a b h
    cases a
    cases b
    cases h
    rfl)

theorem measurable_allocation_function (p : SlabParams) {α : Type*}
    [MeasurableSpace α] (f : Allocation p → α) : Measurable f := by
  let := labelList_countable p
  exact measurable_of_countable f

theorem measurable_anchor (p : SlabParams) (i : Row p) :
    Measurable (fun E : Exposed p => anchor p E i) := by
  let f (L : Allocation p) : Cell p :=
    if h : ∃ v, i ∈ (L v).entries then h.choose else fun _ => ⟨0,p.K.property⟩
  exact (measurable_allocation_function p f).comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))

theorem measurable_accessible (hm : HalfProbabilitiesBorelStatementV2)
    (hb : HalfEventsBorelStatement) (hk : EuclideanKernelMeasurableStatement)
    (p : SlabParams) (hs : standing p) (i j : Row p) :
    MeasurableSet {E | accessibleV2 p E i j} := by
  let : SigmaFinite euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  have hprod := (hm hb hk p hs i j).1.mul (hm hb hk p hs i j).2
  have hsuccess : MeasurableSet {z : Exposed p × R3 |
      ENNReal.ofReal (0.9 : ℝ) ≤ pMinusV2 p z.1 i z.2 * pPlusV2 p z.1 j z.2} :=
    measurableSet_le measurable_const hprod
  have hmass (v w : Cell p) : Measurable (fun E : Exposed p =>
      (euclideanLebesgue.restrict (targetBoxV2 p v w))
        {u | ENNReal.ofReal (0.9 : ℝ) ≤ pMinusV2 p E i u * pPlusV2 p E j u}) :=
    measurable_measure_prodMk_left hsuccess
  have heq : {E | accessibleV2 p E i j} =
      {E | ∀ v : Cell p, anchor p E i = v → ∀ w ∈ targets p v,
        ENNReal.ofReal (0.99 : ℝ) ≤ (euclideanLebesgue.restrict (targetBoxV2 p v w))
          {u | ENNReal.ofReal (0.9 : ℝ) ≤ pMinusV2 p E i u * pPlusV2 p E j u}} := by
    ext E
    constructor
    · intro h v hv
      subst v
      exact h
    · intro h
      exact h (anchor p E i) rfl
  rw [heq]
  refine (Measurable.forall fun v => ?_).setOf
  exact (measurableSet_setOfPred.mp
    (measurableSet_eq_fun (measurable_anchor p i) measurable_const)).imp
      (Measurable.forall fun w => Measurable.forall fun _ =>
        measurableSet_setOfPred.mp (measurableSet_le measurable_const (hmass v w)))

def exposureWithoutIndicators (p : SlabParams) (z : Marked p) : Exposed p :=
  (z.1.1, (fun _ => false, (z.2, fun i =>
    if i ∈ retained p z.2 then Sum.inl () else Sum.inr (z.1.2.1.val i,pathOf p z.1 i))))

theorem measurable_exposureWithoutIndicators (p : SlabParams) :
    Measurable (exposureWithoutIndicators p) := by
  have hret (i : Row p) : MeasurableSet {z : Marked p | i ∈ retained p z.2} :=
    ((measurable_allocation_function p fun L => i ∈ retained p L).comp measurable_snd).setOf
  have hpath (i : Row p) : Measurable (fun z : Marked p => pathOf p z.1 i) := by
    have h : Continuous (fun x : ConfigurationPath p.N (side p) =>
        particlePath p.N (side p) x i) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : ConfigurationPath p.N (side p) × Time => z.1 z.2 i)
      fun_prop
    exact h.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hperm (i : Row p) : Measurable (fun z : Marked p => z.1.2.1.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  exact (measurable_fst.comp measurable_fst).prodMk
    (measurable_const.prodMk (measurable_snd.prodMk (Measurable.of_eval fun i =>
      measurable_const.ite (hret i)
        (measurable_inr.comp ((hperm i).prodMk (hpath i))))))

theorem accessible_exposureWithoutIndicators (p : SlabParams) (z : Marked p)
    (i j : Row p) :
    accessibleV2 p (exposureWithoutIndicators p z) i j ↔ accessibleV2 p (expose p z) i j :=
  Iff.rfl

theorem measurable_accessible_marked (hm : HalfProbabilitiesBorelStatementV2)
    (hb : HalfEventsBorelStatement) (hk : EuclideanKernelMeasurableStatement)
    (p : SlabParams) (hs : standing p) (i j : Row p) :
    MeasurableSet {z : Marked p | accessibleV2 p (expose p z) i j} := by
  have h := (measurable_accessible hm hb hk p hs i j).preimage
    (measurable_exposureWithoutIndicators p)
  exact h

theorem measurable_accessible_assignment (hm : HalfProbabilitiesBorelStatementV2)
    (hb : HalfEventsBorelStatement) (hk : EuclideanKernelMeasurableStatement)
    (p : SlabParams) (hs : standing p) (i : Row p) :
    MeasurableSet {z : Marked p | accessibleV2 p (expose p z) i (z.1.2.1.val i)} := by
  have heq : {z : Marked p | accessibleV2 p (expose p z) i (z.1.2.1.val i)} =
      ⋃ j : Row p, {z : Marked p | z.1.2.1.val i = j} ∩
        {z : Marked p | accessibleV2 p (expose p z) i j} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨z.1.2.1.val i, rfl, h⟩
    · rintro ⟨j, rfl, h⟩
      exact h
  rw [heq]
  refine MeasurableSet.iUnion fun j => ?_
  refine (measurableSet_eq_fun ?_ measurable_const).inter
    (measurable_accessible_marked hm hb hk p hs i j)
  exact (measurable_pi_apply i).comp (measurable_subtype_coe.comp
    (measurable_fst.comp (measurable_snd.comp measurable_fst)))

theorem measurable_accessibleCount (hm : HalfProbabilitiesBorelStatementV2)
    (hb : HalfEventsBorelStatement) (hk : EuclideanKernelMeasurableStatement)
    (p : SlabParams) (hs : standing p) (a : ℕ) (v : Cell p) :
    Measurable (fun z : Marked p => accessibleCountV2 p z a v) := by
  have hgroup (i : Row p) : MeasurableSet {z : Marked p | i ∈ groupRows p z.2 a v} :=
    ((measurable_allocation_function p fun L => i ∈ groupRows p L a v).comp
      measurable_snd).setOf
  have hfiltered : Measurable (fun z : Marked p =>
      (groupRows p z.2 a v).filter
        (fun i => accessibleV2 p (expose p z) i (z.1.2.1.val i))) := by
    apply measurable_finset_iff.mpr
    intro i
    apply measurableSet_setOfPred.mp
    convert (hgroup i).inter (measurable_accessible_assignment hm hb hk p hs i) using 1
    ext z
    simp only [Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
  exact (measurable_of_countable Finset.card).comp hfiltered

theorem AccessBorelStatementV2_holds : SFLean.Full.Fix2.LTOR.AccessBorelStatementV2 := by
  intro hm hb hk p hs
  refine ⟨fun i j => measurable_accessible hm hb hk p hs i j, ?_⟩
  intro mst a F
  have heq : {z : Marked p | F ⊆ vulnerableV2 p mst a z} =
      {z : Marked p | ∀ v ∈ F, accessibleCountV2 p z a v < mst + 2} := by
    ext z
    simp only [Finset.subset_iff, vulnerableV2, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_ofPred_eq]
  rw [heq]
  exact (Measurable.forall fun v => Measurable.forall fun _ =>
    measurableSet_setOfPred.mp (measurableSet_lt
      (measurable_accessibleCount hm hb hk p hs a v) measurable_const)).setOf

end SFLean.Full.W.F2LTO005
