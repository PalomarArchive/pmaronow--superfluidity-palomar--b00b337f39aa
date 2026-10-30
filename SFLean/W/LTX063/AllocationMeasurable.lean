module

public import SFLean.W.LTX063.PathMeasurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LTX063
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem torusDistance_continuous (L : Length) :
    Continuous (fun z : Torus L × Torus L => torusDistance L z.1 z.2) := by
  unfold torusDistance
  fun_prop

theorem intervalRepresentative_measurable (L : Length) (a : ℝ) :
    Measurable (fun z : AddCircle L.val =>
      (QuotientAddGroup.equivIcoMod L.property a z).val) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco L.val a).measurable

theorem inCell_measurable (p : SlabParams) (v : Cell p) :
    MeasurableSet {x | inCell p v x} := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hK : (1 : ℝ) ≤ (side p).val := by
    change (1 : ℝ) ≤ (p.K.val : ℝ)
    exact_mod_cast p.K.property
  have he : {x | inCell p v x} = ⋂ c,
      {x : Torus (side p) |
        (AddCircle.equivIco (side p).val (-(1/2 : ℝ))
          (x c - ((v c).val : ℝ))).val ∈ Ico (-(1/2 : ℝ)) (1/2)} := by
    ext x
    simp only [inCell, mem_setOf_eq, mem_iInter]
    apply forall_congr'
    intro c
    constructor
    · rintro ⟨u, hu, he⟩
      have hr : u ∈ Ico (-(1/2 : ℝ)) (-(1/2 : ℝ) + (side p).val) :=
        ⟨hu.1, by linarith [hu.2]⟩
      have hx : x c - ((v c).val : ℝ) = (u : AddCircle (side p).val) := by
        rw [he, AddCircle.coe_add, add_sub_cancel_left]
      rw [hx, AddCircle.equivIco_coe_eq hr]
      exact hu
    · intro hu
      refine ⟨_, hu, ?_⟩
      have hc := AddCircle.coe_equivIco (p := (side p).val)
        (a := -(1/2 : ℝ)) (y := x c - ((v c).val : ℝ))
      rw [AddCircle.coe_add, hc, add_sub_cancel]
  rw [he]
  apply MeasurableSet.iInter
  intro c
  exact measurableSet_Ico.preimage ((intervalRepresentative_measurable (side p) (-(1/2 : ℝ))).comp
    ((measurable_pi_apply c).sub measurable_const))

theorem terminalSlot_measurable (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.2.1.val i) :=
  (measurable_of_countable (fun π : PermCode p.N => π.val i)).comp measurable_snd.fst

theorem terminalPoint_measurable (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
  have hm : Measurable (fun z : Configuration p.N (side p) × Row p => z.1 z.2) :=
    measurable_from_prod_countable_left (fun j => measurable_pi_apply j)
  exact hm.comp (measurable_fst.snd.prodMk (terminalSlot_measurable p i))

theorem eligible_measurable (p : SlabParams) (i : Row p) :
    MeasurableSet {s | eligible p s i} := by
  have hY : MeasurableSet {s : SlabSample p | ∀ k, k ≠ i →
      s0 p < torusDistance (side p) (s.1.1 i) (s.1.1 k)} := by
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro _
    have hi : Measurable (fun s : SlabSample p => s.1.1 i) :=
      (measurable_pi_apply i).comp measurable_fst.fst
    have hk : Measurable (fun s : SlabSample p => s.1.1 k) :=
      (measurable_pi_apply k).comp measurable_fst.fst
    have hd : Measurable (fun s : SlabSample p =>
        torusDistance (side p) (s.1.1 i) (s.1.1 k)) := by
      unfold torusDistance
      fun_prop
    exact measurableSet_lt measurable_const hd
  have hZ : MeasurableSet {s : SlabSample p | ∀ l, l ≠ s.2.1.val i →
      s0 p < torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)} := by
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro l
    have hidx : MeasurableSet {s : SlabSample p | l = s.2.1.val i} :=
      measurableSet_eq_fun measurable_const (terminalSlot_measurable p i)
    have hl : Measurable (fun s : SlabSample p => s.1.2 l) :=
      (measurable_pi_apply l).comp measurable_fst.snd
    have ht := terminalPoint_measurable p i
    have hdist : Measurable (fun s : SlabSample p =>
        torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)) := by
      unfold torusDistance
      fun_prop
    have hd : MeasurableSet {s : SlabSample p |
        s0 p < torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)} :=
      measurableSet_lt measurable_const hdist
    convert hidx.union hd using 1
    ext s
    simp [imp_iff_not_or]
  have hm := (halfMinus_measurable p).preimage
    (((measurable_pi_apply i).comp measurable_fst.fst).prodMk (pathOf_measurable p i))
  have hp := (halfPlus_measurable p).preimage
    ((terminalPoint_measurable p i).prodMk (pathOf_measurable p i))
  exact hY.inter (hZ.inter (hm.inter hp))

theorem eligibleRows_measurable (p : SlabParams) (v : Cell p) : Measurable (eligibleRows p · v) := by
  apply measurable_to_countable'
  intro E
  have he : {s | eligibleRows p s v = E} =
      ⋂ i, {s : SlabSample p | (i ∈ E) ↔ inCell p v (s.1.1 i) ∧ eligible p s i} := by
    ext s
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hs i
      rw [← hs]
      simp [eligibleRows]
    · intro hs
      ext i
      simpa [eligibleRows] using (hs i).symm
  change MeasurableSet {s | eligibleRows p s v = E}
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hm : MeasurableSet {s : SlabSample p | inCell p v (s.1.1 i) ∧ eligible p s i} :=
    ((inCell_measurable p v).preimage
    ((measurable_pi_apply i).comp measurable_fst.fst)).inter (eligible_measurable p i)
  by_cases hi : i ∈ E
  · simpa only [hi, true_iff] using hm
  · simpa only [hi, false_iff, Set.compl_setOf] using hm.compl

theorem listChoices_nonempty (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    (listChoices p s v).Nonempty := by
  classical
  unfold listChoices
  split_ifs
  · refine ⟨⟨(eligibleRows p s v).toList.take (p.m*p.M)⟩, ?_⟩
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨_, List.mem_permutations.mpr (List.Perm.refl _), rfl⟩
  · exact Finset.singleton_nonempty _

theorem listLaw_probability (p : SlabParams) (s : SlabSample p) (v : Cell p) :
    IsProbabilityMeasure (listLaw p s v) := by
  classical
  have h0 : (listChoices p s v).card ≠ 0 := (listChoices_nonempty p s v).card_pos.ne'
  constructor
  simp [listLaw, Measure.smul_apply, Measure.finset_sum_apply, h0,
    ENNReal.inv_mul_cancel]

theorem allocationLaw_probability (p : SlabParams) (s : SlabSample p) :
    IsProbabilityMeasure (allocationLaw p s) := by
  letI (v : Cell p) := listLaw_probability p s v
  unfold allocationLaw
  infer_instance

theorem allocationLaw_measurable (p : SlabParams) : Measurable (allocationLaw p) := by
  classical
  let fromRows (E : Cell p → Finset (Row p)) : Measure (Allocation p) :=
    Measure.pi (fun v =>
      let choices : Finset (LabelList p) := if p.m*p.M ≤ (E v).card then
        (((E v).toList.permutations.map (fun L => LabelList.mk (List.take (p.m*p.M) L))).toFinset)
        else {⟨[]⟩}
      (choices.card : ℝ≥0∞)⁻¹ • ∑ L ∈ choices, Measure.dirac L)
  have he : allocationLaw p = fromRows ∘ (fun s => eligibleRows p s) := rfl
  rw [he]
  exact (measurable_of_countable fromRows).comp
    (measurable_pi_iff.mpr (eligibleRows_measurable p))

theorem allocationLift_measurable (p : SlabParams) :
    Measurable (fun s => (allocationLaw p s).map (fun L => (s, L))) := by
  let κ : ProbabilityTheory.Kernel (SlabSample p) (Allocation p) :=
    ⟨allocationLaw p, allocationLaw_measurable p⟩
  letI : ProbabilityTheory.IsMarkovKernel κ := ⟨allocationLaw_probability p⟩
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp_rw [Measure.map_apply measurable_prodMk_left hE]
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hE

end SFLean.Full.W.LTX063
