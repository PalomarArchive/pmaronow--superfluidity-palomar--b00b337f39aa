module

public import SFLean.W.LTX063.HalfProbability

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LTX063
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem accessible_measurable (p : SlabParams) (i j : Row p) :
    MeasurableSet {E | accessible p E i j} := by
  have hbase : SFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  letI := hbase
  have hprob : MeasurableSet {z : Exposed p × R3 |
      ENNReal.ofReal (0.9 : ℝ) ≤ pMinus p z.1 i z.2 * pPlus p z.1 j z.2} :=
    measurableSet_le measurable_const ((pMinus_measurable p i).mul (pPlus_measurable p j))
  have hmass (w : Cell p) : Measurable (fun E : Exposed p =>
      (euclideanLebesgue.restrict (cellBox p w))
        {u | ENNReal.ofReal (0.9 : ℝ) ≤ pMinus p E i u * pPlus p E j u}) :=
    measurable_measure_prodMk_left hprob
  have he : {E | accessible p E i j} = ⋂ w,
      ({E | w ∉ targets p (anchor p E i)} ∪
        {E | ENNReal.ofReal (0.99 : ℝ) ≤ (euclideanLebesgue.restrict (cellBox p w))
          {u | ENNReal.ofReal (0.9 : ℝ) ≤ pMinus p E i u * pPlus p E j u}}) := by
    ext E
    simp only [accessible, mem_setOf_eq, mem_iInter, mem_union]
    apply forall_congr'
    intro w
    exact imp_iff_not_or
  rw [he]
  apply MeasurableSet.iInter
  intro w
  have ht : MeasurableSet {E : Exposed p | w ∉ targets p (anchor p E i)} :=
    (Set.to_countable {v : Cell p | w ∉ targets p v}).measurableSet.preimage
      (anchor_measurable p i)
  exact ht.union (measurableSet_le measurable_const (hmass w))

theorem expose_measurable (p : SlabParams) : Measurable (expose p) := by
  classical
  letI := labelList_countable p
  have hbits : Measurable (fun s : SlabSample p => fun i => decide (eligible p s i)) := by
    apply Measurable.of_eval
    intro i
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using eligible_measurable p i
  have hcode (i : Row p) : Measurable (fun z : Marked p =>
      if i ∈ retained p z.2 then Sum.inl () else
        Sum.inr (z.1.2.1.val i, pathOf p z.1 i)) := by
    have hret : MeasurableSet {z : Marked p | i ∈ retained p z.2} :=
      (Set.to_countable {L : Allocation p | i ∈ retained p L}).measurableSet.preimage measurable_snd
    exact measurable_const.ite hret
      (measurable_inr.comp (((terminalSlot_measurable p i).comp measurable_fst).prodMk
        ((pathOf_measurable p i).comp measurable_fst)))
  exact measurable_fst.fst.prodMk (((hbits.comp measurable_fst).prodMk
    (measurable_snd.prodMk (Measurable.of_eval hcode))))

theorem assignedAccessible_measurable (p : SlabParams) (i : Row p) :
    MeasurableSet {z : Marked p | accessible p (expose p z) i (z.1.2.1.val i)} := by
  have he : {z : Marked p | accessible p (expose p z) i (z.1.2.1.val i)} =
      ⋃ j : Row p, {z | z.1.2.1.val i = j} ∩ {z | accessible p (expose p z) i j} := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hz
      exact ⟨_, rfl, hz⟩
    · rintro ⟨j, hj, hz⟩
      simpa only [hj] using hz
  rw [he]
  exact MeasurableSet.iUnion (fun j =>
    (measurableSet_eq_fun ((terminalSlot_measurable p i).comp measurable_fst) measurable_const).inter
      ((accessible_measurable p i j).preimage (expose_measurable p)))

theorem filter_count_measurable {X I : Type*} [MeasurableSpace X] [Fintype I]
    (P : I → X → Prop) (hP : ∀ i, MeasurableSet {x | P i x}) :
    Measurable (fun x => ((Finset.univ.filter (fun i => P i x)).card : ℝ)) := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.measurable_sum _ (fun i _ => measurable_const.ite (hP i) measurable_const)

theorem accessibleCount_measurable (p : SlabParams) (a : ℕ) (v : Cell p) :
    Measurable (fun z => (accessibleCount p z a v : ℝ)) := by
  classical
  letI := labelList_countable p
  let P (i : Row p) (z : Marked p) : Prop :=
    i ∈ groupRows p z.2 a v ∧ accessible p (expose p z) i (z.1.2.1.val i)
  have hp (i : Row p) : MeasurableSet {z | P i z} :=
    ((Set.to_countable {L : Allocation p | i ∈ groupRows p L a v}).measurableSet.preimage
      measurable_snd).inter (assignedAccessible_measurable p i)
  have he : (fun z => (accessibleCount p z a v : ℝ)) =
      fun z => ((Finset.univ.filter (fun i => P i z)).card : ℝ) := by
    funext z
    congr 1
    unfold accessibleCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
  rw [he]
  convert filter_count_measurable P hp using 1
  funext z
  apply congrArg (fun E : Finset (Row p) => (E.card : ℝ))
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem vulnerable_mem_measurable (p : SlabParams) (mst a : ℕ) (v : Cell p) :
    MeasurableSet {z | v ∈ vulnerable p mst a z} := by
  have hm := measurableSet_lt (accessibleCount_measurable p a v)
    (measurable_const : Measurable (fun _ : Marked p => ((mst + 2 : ℕ) : ℝ)))
  simpa only [vulnerable, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_lt] using hm

theorem vulnerable_event_measurable (p : SlabParams) (mst : ℕ)
    (groups : Finset ℕ) (A : Finset (Cell p)) :
    MeasurableSet {z | ∀ v ∈ A, ∃ a ∈ groups, v ∈ vulnerable p mst a z} := by
  have he : {z | ∀ v ∈ A, ∃ a ∈ groups, v ∈ vulnerable p mst a z} =
      ⋂ v ∈ A, ⋃ a ∈ groups, {z | v ∈ vulnerable p mst a z} := by
    ext z
    simp
  rw [he]
  exact MeasurableSet.iInter (fun v => MeasurableSet.iInter (fun _ =>
    MeasurableSet.iUnion (fun a => MeasurableSet.iUnion (fun _ => vulnerable_mem_measurable p mst a v))))

end SFLean.Full.W.LTX063
