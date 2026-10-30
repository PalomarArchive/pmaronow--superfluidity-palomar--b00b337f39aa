module

public import SFLean.W.LTX012.LiftBorel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators Classical

namespace SFLean.Full.W.LTX012
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem measurable_pathOf (p : SlabParams) (i : Row p) :
    Measurable (fun s => pathOf p s i) := by
  have hp : Continuous (fun x : ConfigurationPath p.N (side p) =>
      particlePath p.N (side p) x i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ConfigurationPath p.N (side p) × Time => z.1 z.2 i)
    fun_prop
  exact hp.measurable.comp measurable_snd.snd

theorem measurable_slot (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.2.1.val i) :=
  (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd.fst)

theorem measurable_terminal (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
  have heval : Measurable (fun q : Configuration p.N (side p) × Row p => q.1 q.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact heval.comp (measurable_fst.snd.prodMk (measurable_slot p i))

theorem continuous_torusDistance (L : Length) :
    Continuous (fun z : Torus L × Torus L => torusDistance L z.1 z.2) := by
  unfold torusDistance
  fun_prop

theorem measurableSet_separatedAt (p : SlabParams) (i : Row p) :
    MeasurableSet {X : Configuration p.N (side p) |
      ∀ k, k ≠ i → s0 p < torusDistance (side p) (X i) (X k)} := by
  apply IsOpen.measurableSet
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (show Continuous (fun X : Configuration p.N (side p) =>
      torusDistance (side p) (X i) (X k)) by unfold torusDistance; fun_prop)

theorem measurableSet_eligible (p : SlabParams) (i : Row p) :
    MeasurableSet {s : SlabSample p | eligible p s i} := by
  have hY (k : Row p) : Measurable (fun s : SlabSample p => s.1.1 k) :=
    (measurable_pi_apply k).comp measurable_fst.fst
  have hfirst := (measurableSet_separatedAt p i).preimage
    (measurable_fst.fst : Measurable (fun s : SlabSample p => s.1.1))
  have hsep : MeasurableSet {q : Configuration p.N (side p) × Row p |
      ∀ l, l ≠ q.2 → s0 p < torusDistance (side p) (q.1 q.2) (q.1 l)} := by
    apply measurableSet_setOfPred.mpr
    apply measurable_from_prod_countable_left
    intro j
    exact measurableSet_setOfPred.mp (measurableSet_separatedAt p j)
  have hlast := hsep.preimage
    ((measurable_fst.snd : Measurable (fun s : SlabSample p => s.1.2)).prodMk
      (measurable_slot p i))
  exact hfirst.inter (hlast.inter
    (((measurableSet_halfMinus p).preimage
      ((hY i).prodMk (measurable_pathOf p i))).inter
      ((measurableSet_halfPlus p).preimage
        ((measurable_terminal p i).prodMk (measurable_pathOf p i)))))

theorem measurableSet_shortArc (L : Length) (hL : 1 ≤ L.val) :
    MeasurableSet {x : AddCircle L.val |
      ∃ u ∈ Ico (-(1/2 : ℝ)) (1/2), x = (u : AddCircle L.val)} := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let e := AddCircle.measurableEquivIco L.val (-(1/2 : ℝ))
  have he : {x : AddCircle L.val |
      ∃ u ∈ Ico (-(1/2 : ℝ)) (1/2), x = (u : AddCircle L.val)} =
      e ⁻¹' {u | u.val < (1/2 : ℝ)} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ Ico (-(1/2 : ℝ)) (-(1/2 : ℝ) + L.val) :=
        ⟨hu.1, by linarith [hu.2]⟩
      change ((AddCircle.equivIco L.val (-(1/2 : ℝ)))
        (u : AddCircle L.val)).val < 1/2
      rw [AddCircle.equivIco_coe_of_mem hu']
      exact hu.2
    · intro hx
      exact ⟨(e x).val, ⟨(e x).property.1, hx⟩, AddCircle.coe_equivIco.symm⟩
  rw [he]
  exact (measurableSet_lt measurable_subtype_coe measurable_const).preimage e.measurable

theorem measurableSet_inCell (p : SlabParams) (v : Cell p) :
    MeasurableSet {x | inCell p v x} := by
  have hK : 1 ≤ (side p).val := by
    change (1 : ℝ) ≤ (p.K.val : ℝ)
    exact_mod_cast p.K.property
  have he : {x | inCell p v x} =
      ⋂ c : Fin 3, (fun x : Torus (side p) =>
        x c - (((v c).val : ℝ) : AddCircle (side p).val)) ⁻¹'
        {y | ∃ u ∈ Ico (-(1/2 : ℝ)) (1/2), y = (u : AddCircle (side p).val)} := by
    ext x
    simp only [inCell, mem_ofPred_eq, mem_iInter, mem_preimage]
    apply forall_congr'
    intro c
    apply exists_congr
    intro u
    rw [AddCircle.coe_add]
    exact and_congr_right fun _ => sub_eq_iff_eq_add'.symm
  rw [he]
  exact MeasurableSet.iInter fun c => (measurableSet_shortArc (side p) hK).preimage
    ((measurable_pi_apply c).sub_const _)

theorem measurable_eligibleRows (p : SlabParams) (v : Cell p) :
    Measurable (fun s => eligibleRows p s v) := by
  apply measurable_finset_iff.mpr
  intro i
  apply measurableSet_setOfPred.mp
  convert ((measurableSet_inCell p v).preimage
      ((measurable_pi_apply i).comp (measurable_fst.fst :
        Measurable (fun s : SlabSample p => s.1.1)))).inter (measurableSet_eligible p i) using 1
  ext s
  simp [eligibleRows]

theorem measurable_listChoices (p : SlabParams) (v : Cell p) :
    Measurable (fun s => listChoices p s v) := by
  let F : Finset (Row p) → Finset (LabelList p) := fun E =>
    if p.m*p.M ≤ E.card then
      ((E.toList.permutations.map
        (fun L => LabelList.mk (List.take (p.m*p.M) L))).toFinset) else {⟨[]⟩}
  exact (measurable_of_countable F).comp (measurable_eligibleRows p v)

theorem labelList_countable (p : SlabParams) : Countable (LabelList p) := by
  have hinj : Function.Injective (LabelList.entries : LabelList p → List (Row p)) := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases h
    rfl
  exact hinj.countable

theorem measurable_retained (p : SlabParams) : Measurable (retained p) := by
  let : Countable (LabelList p) := labelList_countable p
  exact measurable_of_countable _

theorem measurable_eligibilityBit (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => decide (eligible p s i)) := by
  apply measurable_to_bool
  convert measurableSet_eligible p i using 1
  ext s
  simp

theorem measurable_expose (p : SlabParams) : Measurable (expose p) := by
  have hbits : Measurable (fun z : Marked p => fun i => decide (eligible p z.1 i)) :=
    Measurable.of_eval fun i => (measurable_eligibilityBit p i).comp measurable_fst
  have hfrozen : Measurable (fun z : Marked p => fun i =>
      if i ∈ retained p z.2 then Sum.inl () else
        Sum.inr (z.1.2.1.val i, pathOf p z.1 i)) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.ite
    · exact (measurableSet_mem_finset i).preimage
        ((measurable_retained p).comp measurable_snd)
    · exact measurable_const
    · exact measurable_inr.comp
        (((measurable_slot p i).comp measurable_fst).prodMk
          ((measurable_pathOf p i).comp measurable_fst))
  exact (measurable_fst.fst : Measurable (fun z : Marked p => z.1.1)).prodMk
    (hbits.prodMk (measurable_snd.prodMk hfrozen))

theorem measurableSet_survives (p : SlabParams) :
    MeasurableSet (survives p.N (side p) (r p)) := by
  have hallowed : IsOpen (allowed p.N (side p) (r p)) := by
    simp only [allowed, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const
        (show Continuous (fun X : Configuration p.N (side p) =>
          torusDistance (side p) (X i) (X j)) by unfold torusDistance; fun_prop)
  have hsurvive := ContinuousMap.isOpen_setOfPred_mapsTo
    (X := Time) isCompact_univ hallowed
  simpa only [survives, mapsTo_univ_iff, mem_ofPred_eq] using hsurvive.measurableSet

theorem measurableSet_validSample (p : SlabParams) :
    MeasurableSet {s | validSample p s} := by
  have hends : MeasurableSet {s : SlabSample p | ∀ i,
      pathOf p s i zeroTime = s.1.1 i ∧
      pathOf p s i oneTime = s.1.2 (s.2.1.val i)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_eq_fun
        ((ContinuousMap.measurable_eval zeroTime).comp (measurable_pathOf p i))
        ((measurable_pi_apply i).comp measurable_fst.fst)).inter
      (measurableSet_eq_fun
        ((ContinuousMap.measurable_eval oneTime).comp (measurable_pathOf p i))
        (measurable_terminal p i))
  exact ((measurableSet_survives p).preimage measurable_snd.snd).inter hends

theorem measurableSet_selected (p : SlabParams) :
    MeasurableSet {z | selected p z} := by
  let : Countable (LabelList p) := labelList_countable p
  have hmem : MeasurableSet {q : Finset (LabelList p) × LabelList p | q.2 ∈ q.1} := by
    apply measurableSet_setOfPred.mpr
    exact measurable_from_prod_countable_left fun L => measurable_finset_mem L
  have hlists : MeasurableSet {z : Marked p | ∀ v, z.2 v ∈ listChoices p z.1 v} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun v => hmem.preimage
      (((measurable_listChoices p v).comp measurable_fst).prodMk
        ((measurable_pi_apply v).comp measurable_snd))
  exact ((measurableSet_validSample p).preimage measurable_fst).inter hlists

theorem ExposureBorelStatement_holds : SFLean.Full.Torus.ExposureBorelStatement := by
  intro p _
  exact ⟨measurable_expose p, measurableSet_selected p⟩

end SFLean.Full.W.LTX012
