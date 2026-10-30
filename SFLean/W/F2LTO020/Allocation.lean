module

public import SFLean.W.F2LTO020.LocalMeasurable

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO020
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def choicesFromRows (p : SlabParams) (J : Finset (Row p)) : Finset (LabelList p) :=
  if p.m * p.M ≤ J.card then
    ((J.toList.permutations.map (fun L => LabelList.mk (L.take (p.m * p.M)))).toFinset)
  else {⟨[]⟩}

def lawFromRows (p : SlabParams) (J : Finset (Row p)) : Measure (LabelList p) :=
  ((choicesFromRows p J).card : ℝ≥0∞)⁻¹ • ∑ L ∈ choicesFromRows p J, Measure.dirac L

theorem lawFromRows_subprob (p : SlabParams) (J : Finset (Row p)) :
    lawFromRows p J univ ≤ 1 := by
  simpa [lawFromRows] using ENNReal.inv_mul_le_one ((choicesFromRows p J).card : ℝ≥0∞)

def allocationFromFlags (p : SlabParams) (b : Cell p → Row p → Bool) : Measure (Allocation p) :=
  Measure.pi (fun v => lawFromRows p (Finset.univ.filter (fun i => b v i = true)))

theorem allocationFromFlags_subprob (p : SlabParams) (b : Cell p → Row p → Bool) :
    allocationFromFlags p b univ ≤ 1 := by
  haveI : ∀ v, IsFiniteMeasure (lawFromRows p (Finset.univ.filter (fun i => b v i = true))) :=
    fun v => ⟨(lawFromRows_subprob p _).trans_lt ENNReal.one_lt_top⟩
  rw [allocationFromFlags, Measure.pi_univ]
  calc
    _ ≤ ∏ _v : Cell p, (1 : ℝ≥0∞) := Finset.prod_le_prod fun v _ => lawFromRows_subprob p _
    _ = 1 := by simp

def eligibilityFlags (p : SlabParams) (s : SlabSample p) (v : Cell p) (i : Row p) : Bool :=
  if inCell p v (s.1.1 i) ∧ eligible p s i then true else false

theorem measurable_eligibilityFlags (p : SlabParams) : Measurable (eligibilityFlags p) := by
  apply Measurable.of_eval
  intro v
  apply Measurable.of_eval
  intro i
  have hm : Measurable (fun s : SlabSample p => s.1.1 i) := by fun_prop
  exact measurable_const.piecewise
    (((measurableSet_inCell p v).preimage hm).inter (measurableSet_eligible p i)) measurable_const

theorem allocation_flags_eq (p : SlabParams) (s : SlabSample p) :
    allocationFromFlags p (eligibilityFlags p s) = allocationLaw p s := by
  apply congrArg Measure.pi
  funext v
  change lawFromRows p (Finset.univ.filter (fun i => eligibilityFlags p s v i = true)) = _
  have hf : Finset.univ.filter (fun i => eligibilityFlags p s v i = true) = eligibleRows p s v := by
    ext i
    simp [eligibilityFlags, eligibleRows]
  rw [hf]
  rfl

theorem measurable_allocationLaw (p : SlabParams) : Measurable (allocationLaw p) := by
  have hm := (measurable_of_countable (allocationFromFlags p)).comp (measurable_eligibilityFlags p)
  simpa only [Function.comp_def, allocation_flags_eq] using hm

theorem allocationLaw_subprob (p : SlabParams) (s : SlabSample p) : allocationLaw p s univ ≤ 1 := by
  rw [← allocation_flags_eq]
  exact allocationFromFlags_subprob p _

theorem measurable_marking (p : SlabParams) :
    Measurable (fun s : SlabSample p => (allocationLaw p s).map (fun L => (s, L))) := by
  have hF : Measurable (fun z : (Cell p → Row p → Bool) × SlabSample p =>
      (allocationFromFlags p z.1).map (fun L => (z.2, L))) := by
    apply measurable_from_prod_countable_right
    intro b
    haveI : IsFiniteMeasure (allocationFromFlags p b) :=
      ⟨(allocationFromFlags_subprob p b).trans_lt ENNReal.one_lt_top⟩
    exact Measurable.map_prodMk_left (ν := allocationFromFlags p b)
  have hm := hF.comp ((measurable_eligibilityFlags p).prodMk measurable_id)
  simpa only [Function.comp_def, allocation_flags_eq, id_eq] using hm

end SFLean.Full.W.F2LTO020
