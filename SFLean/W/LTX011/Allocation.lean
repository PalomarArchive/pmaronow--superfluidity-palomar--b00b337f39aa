module

public import SFLean.W.LTX011.Eligibility

@[expose] public section

/-! The allocation law factors through a finite table and has total mass one. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX011
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def choicesFromRows (p : SlabParams) (a : Finset (Row p)) : Finset (LabelList p) :=
  if p.m*p.M ≤ a.card then
    ((a.toList.permutations.map
      (fun L => LabelList.mk (List.take (p.m*p.M) L))).toFinset) else {⟨[]⟩}

def lawFromRows (p : SlabParams) (a : Cell p → Finset (Row p)) : Measure (Allocation p) :=
  Measure.pi (fun v => ((choicesFromRows p (a v)).card : ℝ≥0∞)⁻¹ •
    ∑ L ∈ choicesFromRows p (a v), Measure.dirac L)

theorem allocationLaw_fromRows (p : SlabParams) (s : SlabSample p) :
    allocationLaw p s = lawFromRows p (eligibleRows p s) := rfl

theorem measurable_allocationLaw (p : SlabParams) (A : Set (Allocation p)) :
    Measurable (fun s => allocationLaw p s A) := by
  have ha : Measurable (fun s : SlabSample p => eligibleRows p s) :=
    measurable_pi_iff.mpr fun v => measurable_eligibleRows p v
  have hl : Measurable (fun a : Cell p → Finset (Row p) => lawFromRows p a A) :=
    measurable_of_countable _
  exact hl.comp ha

theorem listChoices_nonempty (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    (listChoices p s v).Nonempty := by
  unfold listChoices
  split_ifs
  · refine ⟨⟨List.take (p.m*p.M) (eligibleRows p s v).toList⟩, ?_⟩
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨_, List.mem_permutations.mpr (List.Perm.refl _), rfl⟩
  · exact Finset.singleton_nonempty _

theorem listLaw_probability (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    IsProbabilityMeasure (listLaw p s v) := by
  refine ⟨?_⟩
  have hn : ((listChoices p s v).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (listChoices_nonempty p s v)).ne'
  simp only [listLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)

theorem allocationLaw_probability (p : SlabParams) (s : SlabSample p) :
    IsProbabilityMeasure (allocationLaw p s) := by
  let : ∀ v, IsProbabilityMeasure (listLaw p s v) := listLaw_probability p s
  exact Measure.pi.instIsProbabilityMeasure _

theorem AllocationBorelStatement_holds : SFLean.Full.Torus.AllocationBorelStatement := by
  intro p _
  exact ⟨fun A _ => measurable_allocationLaw p A, allocationLaw_probability p⟩

end SFLean.Full.W.LTX011
