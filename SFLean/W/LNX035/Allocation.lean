module

public import SFLean.W.LNX035.Events

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX035
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

abbrev EligibilityCode (p : Parameters) := ActiveCell p → Row p → Bool

def eligibilityCode (p : Parameters) (s : SlabSample p) : EligibilityCode p :=
  fun v i => decide (s.1.1 i ∈ cell v.val ∧ SFLean.Full.NCRI.Local.eligible p s i)

def decodedRows (p : Parameters) (c : EligibilityCode p) (v : ActiveCell p) : Finset (Row p) :=
  Finset.univ.filter (fun i => c v i = true)

def decodedChoices (p : Parameters) (c : EligibilityCode p) (v : ActiveCell p) :
    Finset (LabelList p) :=
  if p.groups*p.perCell ≤ (decodedRows p c v).card then
    (((decodedRows p c v).toList.permutations.map
      (fun L => LabelList.mk (L.take (p.groups*p.perCell)))).toFinset) else {⟨[]⟩}

def decodedLaw (p : Parameters) (c : EligibilityCode p) : Measure (Allocation p) :=
  Measure.pi (fun v => ((decodedChoices p c v).card : ℝ≥0∞)⁻¹ •
    ∑ L ∈ decodedChoices p c v, Measure.dirac L)

theorem decodedRows_code (p : Parameters) (s : SlabSample p) (v : ActiveCell p) :
    decodedRows p (eligibilityCode p s) v = eligibleRows p s v.val := by
  ext i
  simp [decodedRows, eligibilityCode, eligibleRows]

theorem decodedChoices_code (p : Parameters) (s : SlabSample p) (v : ActiveCell p) :
    decodedChoices p (eligibilityCode p s) v = listChoices p s v := by
  simp only [decodedChoices, listChoices, decodedRows_code]

theorem decodedLaw_code (p : Parameters) (s : SlabSample p) :
    decodedLaw p (eligibilityCode p s) = allocationLaw p s := by
  unfold decodedLaw allocationLaw
  congr 1

theorem cell_borel (v : Cell) : MeasurableSet (cell v) := by
  apply measurable_forall_event
  intro c
  exact measurableSet_Ico.preimage (by fun_prop)

theorem measurable_eligibilityCode (p : Parameters) : Measurable (eligibilityCode p) := by
  apply Measurable.of_eval
  intro v
  apply Measurable.of_eval
  intro i
  apply measurable_to_bool
  convert ((cell_borel v.val).preimage
    ((measurable_pi_apply i).comp measurable_fst.fst)).inter (eligibility_borel p i) using 1
  ext s
  simp [eligibilityCode]

theorem allocation_measurable (p : Parameters) (A : Set (Allocation p)) :
    Measurable (fun s => allocationLaw p s A) := by
  have h := (measurable_of_finite (fun c : EligibilityCode p => decodedLaw p c A)).comp
    (measurable_eligibilityCode p)
  simpa only [Function.comp_def, decodedLaw_code] using h

theorem choices_nonempty (p : Parameters) (s : SlabSample p) (v : ActiveCell p) :
    (listChoices p s v).Nonempty := by
  unfold listChoices
  split_ifs
  · refine ⟨⟨((eligibleRows p s v.val).toList).take (p.groups*p.perCell)⟩, ?_⟩
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨_, List.mem_permutations.mpr (List.Perm.refl _), rfl⟩
  · exact Finset.singleton_nonempty _

theorem listLaw_probability (p : Parameters) (s : SlabSample p) (v : ActiveCell p) :
    IsProbabilityMeasure (listLaw p s v) := by
  constructor
  have hpos : (listChoices p s v).card ≠ 0 :=
    Finset.card_ne_zero.mpr (choices_nonempty p s v)
  have hcast : ((listChoices p s v).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos
  simp [listLaw, Measure.smul_apply, Measure.finsetSum_apply, hcast,
    ENNReal.inv_mul_cancel]

theorem allocation_probability (p : Parameters) (s : SlabSample p) :
    IsProbabilityMeasure (allocationLaw p s) := by
  let : ∀ v : ActiveCell p, IsProbabilityMeasure (listLaw p s v) := listLaw_probability p s
  unfold allocationLaw
  infer_instance

end SFLean.Full.W.LNX035
