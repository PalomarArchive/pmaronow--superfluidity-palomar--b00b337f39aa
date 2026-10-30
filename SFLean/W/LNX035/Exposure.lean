module

public import SFLean.W.LNX035.Allocation

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX035
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem retained_borel (p : Parameters) (i : Row p) :
    MeasurableSet {L : Allocation p | i ∈ retained p L} := by
  have heq : {L : Allocation p | i ∈ retained p L} =
      ⋃ v : ActiveCell p, {L : Allocation p | i ∈ (L v).entries} := by
    ext L
    simp [retained]
  rw [heq]
  apply MeasurableSet.iUnion
  intro v
  have hm : MeasurableSet {l : LabelList p | i ∈ l.entries} := trivial
  exact hm.preimage (measurable_pi_apply v)

theorem measurable_eligible_bit (p : Parameters) (i : Row p) :
    Measurable (fun s : SlabSample p => decide (SFLean.Full.NCRI.Local.eligible p s i)) := by
  apply measurable_to_bool
  convert eligibility_borel p i using 1
  ext s
  simp

theorem measurable_expose (p : Parameters) : Measurable (expose p) := by
  unfold expose
  apply Measurable.prodMk measurable_fst.fst
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => (measurable_eligible_bit p i).comp measurable_fst
  · apply Measurable.prodMk measurable_snd
    apply Measurable.of_eval
    intro i
    apply Measurable.ite ((retained_borel p i).preimage measurable_snd) measurable_const
    apply measurable_inr.comp
    apply Measurable.prodMk
    · exact ((measurable_of_finite
        (fun π : SFLean.Full.Defs.Paths.PermCode p.N => π.val i)).comp
          measurable_snd.fst).comp measurable_fst
    · exact (measurable_pathOf p i).comp measurable_fst

theorem survival_borel (p : Parameters) (hΩ : IsOpen p.Ω) :
    MeasurableSet (SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω) := by
  have hU : IsOpen (SFLean.Full.Defs.Paths.dilatedContainer p.Ω (side p)) :=
    isOpenMap_smul₀ (side p).property.ne' p.Ω hΩ
  have hA : IsOpen (SFLean.Full.Defs.Paths.containerAllowed p.N (side p) (r p) p.Ω) := by
    change IsOpen ({X : SFLean.Full.Defs.Paths.Start p.N |
      ∀ i, X i ∈ SFLean.Full.Defs.Paths.dilatedContainer p.Ω (side p)} ∩
      {X : SFLean.Full.Defs.Paths.Start p.N | ∀ i j, i ≠ j → r p < ‖X i-X j‖})
    apply IsOpen.inter
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => hU.preimage (continuous_apply i)
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)
  have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) isCompact_univ hA
  have ho : IsOpen (SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω) := by
    simpa only [SFLean.Full.Defs.Paths.containerSurvives, mapsTo_univ_iff, mem_ofPred_eq] using h
  exact ho.measurableSet

theorem selected_borel (p : Parameters) (hΩ : IsOpen p.Ω) :
    MeasurableSet {z : Marked p | selected p z} := by
  unfold selected
  refine ((survival_borel p hΩ).preimage measurable_fst.snd.snd).inter
    (MeasurableSet.inter ?_ ?_)
  · apply measurable_forall_event
    intro i
    apply MeasurableSet.inter
    · exact measurableSet_eq_fun
        (((ContinuousMap.measurable_eval 0).comp (measurable_pathOf p i)).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_fst.fst.fst)
    · exact measurableSet_eq_fun
        (((ContinuousMap.measurable_eval 1).comp (measurable_pathOf p i)).comp measurable_fst)
        ((measurable_terminal p i).comp measurable_fst)
  · apply measurable_forall_event
    intro v
    have hm : MeasurableSet {q : EligibilityCode p × LabelList p |
        q.2 ∈ decodedChoices p q.1 v} := by
      apply measurableSet_setOfPred.mpr
      apply measurable_from_prod_countable_right
      intro c
      exact measurable_from_top
    have h : MeasurableSet {z : Marked p |
        z.2 v ∈ decodedChoices p (eligibilityCode p z.1) v} :=
      hm.preimage (((measurable_eligibilityCode p).comp measurable_fst).prodMk
      ((measurable_pi_apply v).comp measurable_snd))
    simpa only [preimage_ofPred_eq, decodedChoices_code] using h

theorem AllocationBorelStatement_holds : SFLean.Full.NCRI.Local.AllocationBorelStatement := by
  intro p hp
  exact ⟨eligibility_borel p, allocation_probability p,
    fun A _ => allocation_measurable p A, measurable_expose p, selected_borel p hp.1.1⟩

end SFLean.Full.W.LNX035
