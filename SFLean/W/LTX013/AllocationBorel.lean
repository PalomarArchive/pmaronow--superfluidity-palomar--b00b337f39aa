module

public import SFLean.W.LTX013.Allocation
public import SFLean.W.LTX013.PathEvents
public import SFLean.W.SLW050.MeasureFamilies
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX013
open SFLean.Full.Defs.Paths SFLean.Full.Torus

attribute [local irreducible] side s0 torusDistance pathOf listLaw ordinarySlab

theorem measurable_pathOf (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => pathOf p s i) := by
  unfold pathOf
  have hc : Continuous (fun x : ConfigurationPath p.N (side p) =>
      particlePath p.N (side p) x i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ConfigurationPath p.N (side p) × Time => z.1 z.2 i)
    fun_prop
  exact hc.measurable.comp measurable_snd.snd

theorem measurable_slot (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.2.1.val i) :=
  (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd.fst)

theorem measurable_terminalSlot (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
  have he : Measurable (fun z : Configuration p.N (side p) × Row p => z.1 z.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact he.comp
    (measurable_fst.snd.prodMk (measurable_slot p i))

theorem continuous_torusDistance (L : Length) :
    Continuous (fun xy : Torus L × Torus L => torusDistance L xy.1 xy.2) := by
  unfold torusDistance
  fun_prop

theorem measurableSet_eligible (p : SlabParams) (i : Row p) :
    MeasurableSet {s : SlabSample p | eligible p s i} := by
  unfold eligible
  simp only [setOf_and, setOf_forall]
  refine (MeasurableSet.iInter fun (k : Row p) =>
    MeasurableSet.iInter fun (_ : k ≠ i) => ?_).inter ?_
  · have hm : Measurable (fun s : SlabSample p => (s.1.1 i,s.1.1 k)) :=
      (((measurable_pi_apply i).comp measurable_fst.fst).prodMk
        ((measurable_pi_apply k).comp measurable_fst.fst))
    exact measurableSet_lt measurable_const ((continuous_torusDistance (side p)).measurable.comp hm)
  refine (MeasurableSet.iInter fun (l : Row p) => ?_).inter ?_
  · have he : MeasurableSet {s : SlabSample p | s.2.1.val i = l} :=
      measurableSet_eq_fun (measurable_slot p i) measurable_const
    have ht : MeasurableSet {s : SlabSample p |
        s0 p < torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)} :=
      measurableSet_lt measurable_const ((continuous_torusDistance (side p)).measurable.comp
        ((measurable_terminalSlot p i).prodMk
          ((measurable_pi_apply l).comp measurable_fst.snd)))
    convert he.union ht using 1
    ext s
    simp only [mem_union, mem_setOf_eq]
    tauto
  exact ((measurableSet_halfMinus p).preimage
    (((measurable_pi_apply i).comp measurable_fst.fst).prodMk (measurable_pathOf p i))).inter
      ((measurableSet_halfPlus p).preimage
        ((measurable_terminalSlot p i).prodMk (measurable_pathOf p i)))

theorem measurableSet_inCell (p : SlabParams) (v : Cell p) :
    MeasurableSet {x | inCell p v x} := by
  letI : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hK : (1 : ℝ) ≤ (side p).val := by
    unfold side
    change (1 : ℝ) ≤ (p.K.val : ℝ)
    exact_mod_cast p.K.property
  have hm (c : Fin 3) : MeasurableSet
      {x : AddCircle (side p).val | ∃ u ∈ Ico (-(1/2 : ℝ)) (1/2),
        x = ((v c).val + u : ℝ)} := by
    have he : {x : AddCircle (side p).val | ∃ u ∈ Ico (-(1/2 : ℝ)) (1/2),
        x = ((v c).val + u : ℝ)} =
        (fun u : ℝ => (((v c).val : ℝ) + u : AddCircle (side p).val)) ''
          Ico (-(1/2 : ℝ)) (1/2) := by
      ext x
      simp only [mem_setOf_eq, mem_image]
      exact exists_congr fun u => and_congr_right fun _ => eq_comm
    rw [he]
    apply measurableSet_Ico.image_of_continuousOn_injOn (by fun_prop)
    intro x hx y hy hxy
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show x ∈ Ico (-(1/2 : ℝ)) (-(1/2 : ℝ) + (side p).val) from
        ⟨hx.1, by linarith [hx.2]⟩)
      (show y ∈ Ico (-(1/2 : ℝ)) (-(1/2 : ℝ) + (side p).val) from
        ⟨hy.1, by linarith [hy.2]⟩)).1
    exact add_left_cancel (by simpa only [AddCircle.coe_add] using hxy)
  unfold inCell
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun c => (hm c).preimage (measurable_pi_apply c)

def rowFlags (p : SlabParams) (s : SlabSample p) : Cell p → Row p → Bool :=
  fun v i => decide (inCell p v (s.1.1 i) ∧ eligible p s i)

theorem measurable_rowFlags (p : SlabParams) : Measurable (rowFlags p) := by
  apply Measurable.of_eval
  intro v
  apply Measurable.of_eval
  intro i
  apply measurable_to_bool
  simpa only [rowFlags, preimage, mem_singleton_iff, decide_eq_true_eq, setOf_and,
    mem_setOf_eq] using
    ((measurableSet_inCell p v).preimage (by fun_prop)).inter (measurableSet_eligible p i)

def flagChoices (p : SlabParams) (b : Cell p → Row p → Bool) (v : Cell p) :
    Finset (LabelList p) :=
  let I := Finset.univ.filter (fun i => b v i = true)
  if p.m*p.M ≤ I.card then
    ((I.toList.permutations.map (fun L => LabelList.mk (List.take (p.m*p.M) L))).toFinset)
  else {⟨[]⟩}

theorem flagChoices_rowFlags (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    flagChoices p (rowFlags p s) v = listChoices p s v := by
  simp only [flagChoices, rowFlags, decide_eq_true_eq, listChoices, eligibleRows]

theorem measurable_allocationLaw (p : SlabParams) : Measurable (allocationLaw p) := by
  let F : (Cell p → Row p → Bool) → Measure (Allocation p) := fun b =>
    Measure.pi fun v => ((flagChoices p b v).card : ℝ≥0∞)⁻¹ •
      ∑ L ∈ flagChoices p b v, Measure.dirac L
  have he : allocationLaw p = F ∘ rowFlags p := by
    funext s
    simp only [F, Function.comp_def, flagChoices_rowFlags, allocationLaw, listLaw]
    exact congrArg Measure.pi (funext fun v => by unfold listLaw; rfl)
  rw [he]
  exact (measurable_of_finite F).comp (measurable_rowFlags p)

theorem measurable_marking (p : SlabParams) :
    Measurable (fun s : SlabSample p => (allocationLaw p s).map (fun L => (s,L))) := by
  letI : ∀ s, IsProbabilityMeasure (allocationLaw p s) := allocationLaw_probability p
  exact SFLean.Full.W.SLW050.measurable_pair_finite _ (measurable_allocationLaw p)
    id measurable_id

theorem markedSlab_probability (p : SlabParams)
    (hp : IsProbabilityMeasure (ordinarySlab p)) : IsProbabilityMeasure (markedSlab p) := by
  letI := hp
  letI : ∀ s, IsProbabilityMeasure (allocationLaw p s) := allocationLaw_probability p
  constructor
  rw [markedSlab, Measure.bind_apply MeasurableSet.univ (measurable_marking p).aemeasurable]
  simp only [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    preimage_univ, measure_univ, lintegral_one]

end SFLean.Full.W.LTX013
