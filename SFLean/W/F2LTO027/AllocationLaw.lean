module

public import SFLean.W.F2LTO027.PathMeasurable
public import SFLean.W.PATH025.KernelBorel
public import SFLean.W.PATH013.Domains
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO027
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem measurable_pathOf (p : SlabParams) (i : Row p) : Measurable (fun s => pathOf p s i) := by
  have h : Continuous (fun x : ConfigurationPath p.N (side p) =>
      particlePath p.N (side p) x i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : ConfigurationPath p.N (side p) × Time => q.1 q.2 i)
    fun_prop
  exact h.measurable.comp measurable_snd.snd

theorem measurable_permutation (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.2.1.val i) :=
  (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd.fst)

theorem measurable_matched_endpoint (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
  have hev : Measurable (fun q : Configuration p.N (side p) × Row p => q.1 q.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact hev.comp (measurable_fst.snd.prodMk (measurable_permutation p i))

theorem eligible_measurable (p : SlabParams) (i : Row p) :
    MeasurableSet {s : SlabSample p | eligible p s i} := by
  have hm : Measurable (fun s : SlabSample p => (s.1.1 i,pathOf p s i)) :=
    (by fun_prop : Measurable (fun s : SlabSample p => s.1.1 i)).prodMk (measurable_pathOf p i)
  have hp : Measurable (fun s : SlabSample p => (s.1.2 (s.2.1.val i),pathOf p s i)) :=
    (measurable_matched_endpoint p i).prodMk (measurable_pathOf p i)
  have hsep₁ : MeasurableSet {s : SlabSample p | ∀ k, k ≠ i →
      s0 p < torusDistance (side p) (s.1.1 i) (s.1.1 k)} := by
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro _
    exact measurableSet_lt measurable_const (by unfold torusDistance; fun_prop)
  have hsep₂ : MeasurableSet {s : SlabSample p | ∀ l, l ≠ s.2.1.val i →
      s0 p < torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)} := by
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro l
    apply MeasurableSet.imp
    · exact (measurableSet_eq_fun measurable_const (measurable_permutation p i)).compl
    · apply measurableSet_lt measurable_const
      have h := measurable_matched_endpoint p i
      unfold torusDistance
      fun_prop
  exact hsep₁.inter (hsep₂.inter
    (((halfMinus_measurable p).preimage hm).inter ((halfPlus_measurable p).preimage hp)))

theorem inCell_measurable (p : SlabParams) (v : Cell p) :
    MeasurableSet {x | inCell p v x} := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have heq : {x | inCell p v x} = {x : Torus (side p) | ∀ c,
      (AddCircle.equivIco (side p).val (-(1/2 : ℝ)) (x c)).val ∈
        Ico ((v c).val-1/2 : ℝ) ((v c).val+1/2)} := by
    ext x
    constructor
    · intro hx c
      obtain ⟨u,hu,hxu⟩ := hx c
      have hv0 : (0 : ℝ) ≤ (v c).val := Nat.cast_nonneg _
      have hvK : ((v c).val : ℝ)+1 ≤ p.K.val := by exact_mod_cast (v c).isLt
      have hrange : ((v c).val : ℝ)+u ∈ Ico (-(1/2 : ℝ)) (-(1/2 : ℝ)+(side p).val) :=
        ⟨by linarith [hu.1],by change _ < -(1/2 : ℝ)+p.K.val; linarith [hu.2]⟩
      rw [hxu,AddCircle.equivIco_coe_eq hrange]
      constructor <;> linarith [hu.1,hu.2]
    · intro hx c
      refine ⟨(AddCircle.equivIco (side p).val (-(1/2 : ℝ)) (x c)).val-(v c).val,
        ⟨by linarith [(hx c).1],by linarith [(hx c).2]⟩,?_⟩
      convert (AddCircle.coe_equivIco (p := (side p).val) (a := -(1/2 : ℝ))).symm using 1 <;> ring
  rw [heq]
  simp only [setOf_forall,ofPred_forall]
  apply MeasurableSet.iInter
  intro c
  have hrep : Measurable (fun x : AddCircle (side p).val =>
      (AddCircle.equivIco (side p).val (-(1/2 : ℝ)) x).val) := by
    apply measurable_of_continuousOn_compl_singleton ((-(1/2 : ℝ) : ℝ) : AddCircle (side p).val)
    intro x hx
    exact (continuousAt_subtype_val.comp
      (AddCircle.continuousAt_equivIco (side p).val (-(1/2 : ℝ)) hx)).continuousWithinAt
  exact measurableSet_Ico.preimage (hrep.comp (measurable_pi_apply c))

theorem measurable_eligibleRows (p : SlabParams) (v : Cell p) :
    Measurable (fun s => eligibleRows p s v) := by
  apply measurable_finset_iff.mpr
  intro i
  apply measurableSet_setOfPred.mp
  simpa only [Set.preimage_setOf_eq,Set.setOf_and,eligibleRows,Finset.mem_filter,
    Finset.mem_univ,true_and] using
    ((inCell_measurable p v).preimage (by fun_prop : Measurable (fun s : SlabSample p => s.1.1 i))).inter
      (eligible_measurable p i)

theorem measurable_allocationLaw (p : SlabParams) : Measurable (allocationLaw p) := by
  let B (s : SlabSample p) : Cell p → Finset (Row p) := fun v => eligibleRows p s v
  let F (b : Cell p → Finset (Row p)) : Measure (Allocation p) :=
    Measure.pi (fun v =>
      let choices : Finset (LabelList p) := if p.m*p.M ≤ (b v).card then
        (((b v).toList.permutations.map (fun L => LabelList.mk (L.take (p.m*p.M)))).toFinset)
        else {⟨[]⟩}
      (choices.card : ℝ≥0∞)⁻¹ • ∑ L ∈ choices, Measure.dirac L)
  exact (measurable_of_countable F).comp (Measurable.of_eval (measurable_eligibleRows p))

theorem listLaw_finite (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    IsFiniteMeasure (listLaw p s v) := by
  constructor
  calc
    listLaw p s v univ = ((listChoices p s v).card : ℝ≥0∞)⁻¹ * (listChoices p s v).card := by
      simp [listLaw,Measure.smul_apply,Measure.finsetSum_apply]
    _ ≤ 1 := ENNReal.inv_mul_le_one _
    _ < ⊤ := ENNReal.one_lt_top

theorem allocationLaw_finite (p : SlabParams) (s : SlabSample p) :
    IsFiniteMeasure (allocationLaw p s) := by
  letI : ∀ v, IsFiniteMeasure (listLaw p s v) := listLaw_finite p s
  unfold allocationLaw
  infer_instance

theorem measurable_pair_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (κ : A → Measure B) (hκ : Measurable κ) (hfin : ∀ a, IsFiniteMeasure (κ a)) :
    Measurable (fun a => (κ a).map (Prod.mk a)) := by
  let q : Kernel A B := ⟨κ,hκ⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simpa only [q,Measure.map_apply measurable_prodMk_left hs,Kernel.coe_mk] using
    (Kernel.measurable_kernel_prodMk_left_of_finite (κ := q) hs hfin)

theorem measurable_marked_family (p : SlabParams) :
    Measurable (fun s => (allocationLaw p s).map (fun L => (s,L))) :=
  measurable_pair_map _ (measurable_allocationLaw p) (allocationLaw_finite p)

theorem labelList_countable (p : SlabParams) : Countable (LabelList p) := by
  apply Function.Injective.countable (f := LabelList.entries)
  intro a b h
  cases a
  cases b
  cases h
  rfl

theorem measurable_listChoices (p : SlabParams) (v : Cell p) :
    Measurable (fun s => listChoices p s v) := by
  let F (b : Finset (Row p)) : Finset (LabelList p) := if p.m*p.M ≤ b.card then
    ((b.toList.permutations.map (fun L => LabelList.mk (L.take (p.m*p.M)))).toFinset)
    else {⟨[]⟩}
  exact (measurable_of_countable F).comp (measurable_eligibleRows p v)

theorem allocation_selection_measurable (p : SlabParams) (v : Cell p) :
    MeasurableSet {z : Marked p | z.2 v ∈ listChoices p z.1 v} := by
  letI := labelList_countable p
  have hm : Measurable (fun z : Marked p => (listChoices p z.1 v,z.2 v)) :=
    ((measurable_listChoices p v).comp measurable_fst).prodMk
      ((measurable_pi_apply v).comp measurable_snd)
  exact measurableSet_setOfPred.mpr
    ((measurable_of_countable (fun q : Finset (LabelList p) × LabelList p => q.2 ∈ q.1)).comp hm)

theorem validSample_measurable (p : SlabParams) :
    MeasurableSet {s | validSample p s} := by
  apply (((PATH013.DomainMeasurableStatement_holds.1 p.N (side p) (r p)).2.measurableSet).preimage
    (measurable_snd.snd : Measurable (fun s : SlabSample p => s.2.2))).inter
  apply Measurable.setOf
  apply Measurable.forall
  intro i
  apply measurableSet_setOfPred.mp
  exact (measurableSet_eq_fun
    ((ContinuousMap.measurable_eval zeroTime).comp (measurable_pathOf p i))
    (by fun_prop)).inter (measurableSet_eq_fun
      ((ContinuousMap.measurable_eval oneTime).comp (measurable_pathOf p i))
      (measurable_matched_endpoint p i))

theorem selected_measurable (p : SlabParams) : MeasurableSet {z | selected p z} := by
  apply ((validSample_measurable p).preimage measurable_fst).inter
  exact (Measurable.forall fun v =>
    measurableSet_setOfPred.mp (allocation_selection_measurable p v)).setOf

theorem listLaw_selected (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    ∀ᵐ L ∂listLaw p s v, L ∈ listChoices p s v := by
  unfold listLaw
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro L hL
  exact (ae_dirac_iff (show MeasurableSet {L | L ∈ listChoices p s v} from trivial)).mpr hL

theorem allocationLaw_selected (p : SlabParams) (s : SlabSample p) :
    ∀ᵐ L ∂allocationLaw p s, ∀ v, L v ∈ listChoices p s v := by
  letI : ∀ v, IsFiniteMeasure (listLaw p s v) := listLaw_finite p s
  apply ae_all_iff.mpr
  intro v
  exact (Measure.tendsto_eval_ae_ae (μ := fun w => listLaw p s w) (i := v)) (listLaw_selected p s v)

end SFLean.Full.W.F2LTO027
