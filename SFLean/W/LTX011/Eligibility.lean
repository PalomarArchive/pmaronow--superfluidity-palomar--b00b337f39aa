module

public import SFLean.W.LTX011.Paths
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

/-! Measurable eligibility and finite tables of eligible rows. -/

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators ENNReal Classical

namespace SFLean.Full.W.LTX011
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem measurable_pathOf (p : SlabParams) (i : Row p) : Measurable (fun s => pathOf p s i) := by
  let : BorelSpace (Configuration p.N (side p)) := Pi.borelSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply i).comp ((ContinuousMap.measurable_eval t).comp
    (measurable_snd.comp measurable_snd))

theorem measurable_slot (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.2.1.val i) :=
  (measurable_pi_apply i).comp (measurable_subtype_coe.comp
    (measurable_fst.comp measurable_snd))

theorem measurable_terminalSlot (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
  have he : Measurable (fun z : Configuration p.N (side p) × Row p => z.1 z.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact he.comp ((measurable_snd.comp measurable_fst).prodMk
    (measurable_slot p i))

theorem measurableSet_eligible (p : SlabParams) (i : Row p) :
    MeasurableSet {s : SlabSample p | eligible p s i} := by
  have hm := (measurableSet_halfMinus p).preimage
    ((by fun_prop : Measurable (fun s : SlabSample p => s.1.1 i)).prodMk
      (measurable_pathOf p i))
  have hp := (measurableSet_halfPlus p).preimage
    ((measurable_terminalSlot p i).prodMk
      (measurable_pathOf p i))
  have hstart : MeasurableSet {s : SlabSample p |
      ∀ k, k ≠ i → s0 p < torusDistance (side p) (s.1.1 i) (s.1.1 k)} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    apply measurableSet_lt measurable_const
    unfold torusDistance
    fun_prop
  have hend : MeasurableSet {s : SlabSample p |
      ∀ l, l ≠ s.2.1.val i →
        s0 p < torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun l => ?_
    have he : MeasurableSet {s : SlabSample p | l = s.2.1.val i} :=
      measurableSet_eq_fun measurable_const (measurable_slot p i)
    have hd : MeasurableSet {s : SlabSample p |
        s0 p < torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)} := by
      apply measurableSet_lt measurable_const
      unfold torusDistance
      apply Measurable.sqrt
      apply Finset.measurable_sum
      intro c _
      exact (((measurable_pi_apply c).comp (measurable_terminalSlot p i)).dist
        (by fun_prop)).pow_const 2
    simpa only [Set.union_def, mem_ofPred_eq, imp_iff_not_or, ne_eq, not_not] using he.union hd
  exact hstart.inter (hend.inter (hm.inter hp))

theorem measurableSet_inCell (p : SlabParams) (v : Cell p) :
    MeasurableSet {x : Torus (side p) | inCell p v x} := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hK : (1 : ℝ) ≤ (side p).val := by
    change (1 : ℝ) ≤ (p.K.val : ℝ)
    exact_mod_cast (Nat.succ_le_iff.mpr p.K.property)
  have hc (c : Fin 3) : MeasurableSet
      ((fun u : ℝ => (((v c).val : ℝ) + u : AddCircle (side p).val)) '' Ico (-(1/2 : ℝ)) (1/2)) := by
    apply measurableSet_Ico.image_of_continuousOn_injOn (by fun_prop)
    intro x hx y hy hxy
    have hx' : ((v c).val : ℝ) + x ∈
        Ico (((v c).val : ℝ)-1/2) ((((v c).val : ℝ)-1/2)+(side p).val) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : ((v c).val : ℝ) + y ∈
        Ico (((v c).val : ℝ)-1/2) ((((v c).val : ℝ)-1/2)+(side p).val) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx' hy').mp hxy
    linarith
  have he : {x : Torus (side p) | inCell p v x} =
      ⋂ c : Fin 3, (fun x : Torus (side p) => x c) ⁻¹'
        ((fun u : ℝ => (((v c).val : ℝ) + u : AddCircle (side p).val)) ''
          Ico (-(1/2 : ℝ)) (1/2)) := by
    ext x
    simp only [inCell, mem_ofPred_eq, mem_iInter, mem_preimage, mem_image]
    exact forall_congr' fun c => exists_congr fun u => and_congr_right fun _ => eq_comm
  rw [he]
  exact MeasurableSet.iInter fun c => (hc c).preimage (measurable_pi_apply c)

theorem measurable_eligibleRows (p : SlabParams) (v : Cell p) :
    Measurable (fun s => eligibleRows p s v) := by
  apply measurable_to_countable'
  intro a
  have he : (fun s => eligibleRows p s v) ⁻¹' {a} =
      ⋂ i : Row p, {s : SlabSample p |
        i ∈ a ↔ inCell p v (s.1.1 i) ∧ eligible p s i} := by
    ext s
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h i
      rw [← h]
      simp only [eligibleRows, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro h
      ext i
      simpa only [eligibleRows, Finset.mem_filter, Finset.mem_univ, true_and] using (h i).symm
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have hi := ((measurableSet_inCell p v).preimage
    (by fun_prop : Measurable (fun s : SlabSample p => s.1.1 i))).inter
      (measurableSet_eligible p i)
  change MeasurableSet {s : SlabSample p | inCell p v (s.1.1 i) ∧ eligible p s i} at hi
  by_cases h : i ∈ a
  · simpa only [h, true_iff] using hi
  · simpa only [h, false_iff, ← Set.compl_ofPred] using hi.compl

end SFLean.Full.W.LTX011
