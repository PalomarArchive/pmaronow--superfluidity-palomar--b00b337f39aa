module

public import SFLean.W.LNX034.Borel
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX034
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem listChoices_nonempty (p : Parameters) (s : SlabSample p) (v : ActiveCell p) :
    (listChoices p s v).Nonempty := by
  unfold listChoices
  split_ifs
  · refine ⟨⟨(eligibleRows p s v.val).toList.take (p.groups*p.perCell)⟩, ?_⟩
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨_, List.mem_permutations.mpr (List.Perm.refl _), rfl⟩
  · exact Finset.singleton_nonempty _

theorem listLaw_probability (p : Parameters) (s : SlabSample p) (v : ActiveCell p) :
    IsProbabilityMeasure (listLaw p s v) := by
  constructor
  simp only [listLaw, Measure.smul_apply, Measure.finset_sum_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), Finset.sum_const, smul_eq_mul, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel
    (by exact_mod_cast (listChoices_nonempty p s v).card_ne_zero) (by simp)

theorem allocationLaw_probability (p : Parameters) (s : SlabSample p) :
    IsProbabilityMeasure (allocationLaw p s) := by
  letI := fun v => listLaw_probability p s v
  unfold allocationLaw
  infer_instance

theorem cell_borel (v : Cell) : MeasurableSet (cell v) := by
  simp only [cell, setOf_forall]
  exact MeasurableSet.iInter fun c => measurableSet_Ico.preimage (by fun_prop)

def rowSignature (p : Parameters) (v : ActiveCell p) (s : SlabSample p) : Row p → Bool :=
  fun i => decide (s.1.1 i ∈ cell v.val ∧ Local.eligible p s i)

theorem rowSignature_measurable (p : Parameters) (v : ActiveCell p) :
    Measurable (rowSignature p v) := by
  apply Measurable.of_eval
  intro i
  apply measurable_to_bool
  simpa only [rowSignature, preimage, mem_singleton_iff, decide_eq_true_eq, setOf_and] using
    ((cell_borel v.val).preimage (by fun_prop : Measurable (fun s : SlabSample p => s.1.1 i))).inter
      (eligible_borel p i)

def signatureChoices (p : Parameters) (b : Row p → Bool) : Finset (LabelList p) :=
  let I := Finset.univ.filter (fun i => b i = true)
  if p.groups*p.perCell ≤ I.card then
    ((I.toList.permutations.map (fun L => LabelList.mk (L.take (p.groups*p.perCell)))).toFinset)
  else {⟨[]⟩}

theorem listChoices_eq_signatureChoices (p : Parameters) (s : SlabSample p) (v : ActiveCell p) :
    listChoices p s v = signatureChoices p (rowSignature p v s) := by
  simp only [listChoices, signatureChoices, rowSignature, decide_eq_true_eq, eligibleRows]

theorem listLaw_measurable (p : Parameters) (v : ActiveCell p) : Measurable (fun s => listLaw p s v) := by
  let F (b : Row p → Bool) : Measure (LabelList p) :=
    ((signatureChoices p b).card : ℝ≥0∞)⁻¹ •
      ∑ L ∈ signatureChoices p b, Measure.dirac L
  have hF : Measurable F := measurable_of_finite F
  simpa only [F, listLaw, listChoices_eq_signatureChoices, Function.comp_def] using
    hF.comp (rowSignature_measurable p v)

theorem allocationLaw_measurable (p : Parameters) : Measurable (allocationLaw p) := by
  letI := fun s v => listLaw_probability p s v
  letI := fun s => allocationLaw_probability p s
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨A, hA, rfl⟩
    simp only [allocationLaw, Measure.pi_pi]
    exact Finset.measurable_prod _ fun v _ =>
      (Measure.measurable_coe (show MeasurableSet (A v) from hA v (mem_univ v))).comp
        (listLaw_measurable p v)
  · simp only [allocationLaw, Measure.pi_univ]
    exact Finset.measurable_prod _ fun v _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (listLaw_measurable p v)

theorem choices_borel (p : Parameters) :
    MeasurableSet {z : Marked p | ∀ v, z.2 v ∈ listChoices p z.1 v} := by
  have hchoice (v : ActiveCell p) :
      MeasurableSet {z : Marked p | z.2 v ∈ listChoices p z.1 v} := by
    have hm : Measurable (fun z : Marked p => (rowSignature p v z.1,z.2 v)) :=
      ((rowSignature_measurable p v).comp measurable_fst).prodMk
        ((measurable_pi_apply v).comp measurable_snd)
    have hS : MeasurableSet {z : (Row p → Bool) × LabelList p |
        z.2 ∈ signatureChoices p z.1} := by
      have he : {z : (Row p → Bool) × LabelList p | z.2 ∈ signatureChoices p z.1} =
          ⋃ b : Row p → Bool, {b} ×ˢ (signatureChoices p b : Set (LabelList p)) := by
        ext z
        simp
      rw [he]
      exact MeasurableSet.iUnion fun b => (measurableSet_singleton b).prod
        (signatureChoices p b).measurableSet
    simpa only [listChoices_eq_signatureChoices, preimage, mem_setOf_eq] using hS.preimage hm
  simpa only [setOf_forall] using MeasurableSet.iInter hchoice

theorem allocationLaw_supported (p : Parameters) (s : SlabSample p) :
    ∀ᵐ L ∂allocationLaw p s, ∀ v, L v ∈ listChoices p s v := by
  letI := fun v => listLaw_probability p s v
  apply ae_all_iff.mpr
  intro v
  apply (Measure.tendsto_eval_ae_ae (μ := listLaw p s) (i := v))
  apply Measure.ae_smul_measure
  change ∀ᵐ L ∂∑ L ∈ listChoices p s v, Measure.dirac L, L ∈ listChoices p s v
  simp only [ae_finsetSum_measure_iff]
  intro L hL
  exact (ae_dirac_iff (listChoices p s v).measurableSet).mpr hL

end SFLean.Full.W.LNX034
