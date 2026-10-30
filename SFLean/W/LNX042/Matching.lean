module

public import SFLean.W.LNX042.Events
public import SFLean.W.LNX042.Measures

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX042
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_rowKernel (p : Parameters) (i j : Row p) :
    Measurable (fun E => rowKernel p E i j) := by
  have hep : Measurable (fun E : Exposed p => (E.1.1 i, E.1.2 j)) :=
    ((measurable_pi_apply i).comp
      (measurable_fst.fst : Measurable (fun E : Exposed p => E.1.1))).prodMk
        ((measurable_pi_apply j).comp
          (measurable_fst.snd : Measurable (fun E : Exposed p => E.1.2)))
  have hm : Measurable (fun E : Exposed p =>
      bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)) := by
    convert (measurable_bridgeMeasure (delta p)).comp hep using 1
    rfl
  convert measurable_family_restrict _ hm
    (fun E => finite_bridgeMeasure (delta p) _ _) _ (permitted_borel p i j) using 1
  rfl

theorem finite_rowKernel (p : Parameters) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (rowKernel p E i j) := by
  letI := finite_bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)
  unfold rowKernel
  infer_instance

theorem measurable_referenceRow (p : Parameters) (π : Equiv.Perm (Row p)) (i : Row p) :
    Measurable (fun E => referenceRow p E π i) := by
  exact (measurable_rowKernel p i (π i)).ite (rows_mem_borel p i)
    (Measure.measurable_dirac.comp (measurable_frozenPath p i))

theorem finite_referenceRow (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) : IsFiniteMeasure (referenceRow p E π i) := by
  unfold referenceRow
  split_ifs
  · exact finite_rowKernel p E i (π i)
  · infer_instance

theorem pass_borel (p : Parameters) (i k : Row p) :
    MeasurableSet {z : Exposed p × (Row p → Path) | pass p z.1 i k (z.2 i) (z.2 k)} := by
  have ha : Measurable (fun E : Exposed p => (anchor p E i, anchor p E k)) :=
    (measurable_anchor p i).prodMk (measurable_anchor p k)
  have hm : Measurable (fun E : Exposed p =>
      cellDistance (anchor p E i) (anchor p E k)) := by
    convert (measurable_of_countable (fun v : Cell × Cell => cellDistance v.1 v.2)).comp ha using 1
    rfl
  have hdist : MeasurableSet {z : Exposed p × (Row p → Path) |
      cellDistance (anchor p z.1 i) (anchor p z.1 k) ≤ 123} :=
    measurableSet_le (hm.comp measurable_fst) measurable_const
  have hsep : MeasurableSet {z : Exposed p × (Row p → Path) |
      ∀ s : Time, r p < dist (z.2 i s) (z.2 k s)} := by
    have hf : Measurable (fun z : Exposed p × (Row p → Path) => (z.2 i, z.2 k)) :=
      ((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
    convert (path_separation_borel (r p)).preimage hf using 1
    rfl
  exact hdist.imp hsep

theorem pairCheck_borel (p : Parameters) :
    MeasurableSet {z : Exposed p × (Row p → Path) | pairCheck p z.1 z.2} := by
  have hr (i : Row p) : MeasurableSet {z : Exposed p × (Row p → Path) |
      i ∈ rows p z.1} := (rows_mem_borel p i).preimage measurable_fst
  have h (i k : Row p) : MeasurableSet {z : Exposed p × (Row p → Path) |
      i ∈ rows p z.1 → k ∈ rows p z.1 → i < k → pass p z.1 i k (z.2 i) (z.2 k)} :=
    (hr i).imp ((hr k).imp ((MeasurableSet.const (i < k)).imp (pass_borel p i k)))
  have heq : {z : Exposed p × (Row p → Path) | pairCheck p z.1 z.2} =
      {z | ∀ i k, i ∈ rows p z.1 → k ∈ rows p z.1 → i < k →
        pass p z.1 i k (z.2 i) (z.2 k)} := by
    ext z
    simp only [pairCheck, mem_setOf_eq]
    constructor
    · intro hz i k hi hk
      exact hz i hi k hk
    · intro hz i hi k hk
      exact hz i k hi hk
  rw [heq]
  simpa only [setOf_forall] using MeasurableSet.iInter (fun i => MeasurableSet.iInter (h i))

theorem matchesFrozen_borel (p : Parameters) (π : Equiv.Perm (Row p)) :
    MeasurableSet {E : Exposed p | matchesFrozen p E π} := by
  let test (i : Row p) : Unit ⊕ (Row p × Path) → Bool :=
    Sum.elim (fun _ => true) (fun jw => decide (π i = jw.1))
  have ht (i : Row p) : Measurable (test i) :=
    Measurable.sumElim measurable_const
      ((measurable_of_countable (fun j : Row p => decide (π i = j))).comp measurable_fst)
  have hm (i : Row p) : MeasurableSet {E : Exposed p | test i (E.2.2.2 i) = true} :=
    measurableSet_eq_fun ((ht i).comp
      ((measurable_pi_apply i).comp measurable_snd.snd.snd)) measurable_const
  have heq : {E : Exposed p | matchesFrozen p E π} =
      {E | ∀ i, test i (E.2.2.2 i) = true} := by
    ext E
    simp only [mem_setOf_eq, matchesFrozen]
    constructor
    · intro h i
      cases hi : E.2.2.2 i with
      | inl u => rfl
      | inr jw => simpa [test, hi] using h i jw.1 jw.2 hi
    · intro h i j w hij
      simpa [test, hij] using h i
  rw [heq]
  simpa only [setOf_forall] using MeasurableSet.iInter hm

theorem measurable_joinRows (p : Parameters) : Measurable (joinRows p) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)

theorem measurable_reconstruct (p : Parameters) (π : Equiv.Perm (Row p)) :
    Measurable (fun z : Exposed p × (Row p → Path) => reconstruct p z.1 π z.2) := by
  exact (measurable_fst.fst.prodMk
    (measurable_const.prodMk ((measurable_joinRows p).comp measurable_snd))).prodMk
      measurable_fst.snd.snd.fst

theorem measurable_matchingMeasure (p : Parameters) (π : Equiv.Perm (Row p)) :
    Measurable (fun E => matchingMeasure p E π) := by
  have hprod := measurable_family_pi (fun i E => referenceRow p E π i)
    (measurable_referenceRow p π) (fun i E => finite_referenceRow p E π i)
  have hprodFinite (E : Exposed p) :
      IsFiniteMeasure (Measure.pi (referenceRow p E π)) := by
    letI := finite_referenceRow p E π
    infer_instance
  have hres := measurable_family_restrict _ hprod hprodFinite _ (pairCheck_borel p)
  have hresFinite (E : Exposed p) :
      IsFiniteMeasure ((Measure.pi (referenceRow p E π)).restrict {z | pairCheck p E z}) := by
    letI := hprodFinite E
    infer_instance
  exact (measurable_family_map _ hres hresFinite _ (measurable_reconstruct p π)).ite
    (matchesFrozen_borel p π) measurable_const

theorem measurable_matchingRaw (p : Parameters) : Measurable (matchingRaw p) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [matchingRaw, Measure.sum_apply _ hA]
  exact Measurable.tsum fun π => (Measure.measurable_coe hA).comp (measurable_matchingMeasure p π)

end SFLean.Full.W.LNX042
