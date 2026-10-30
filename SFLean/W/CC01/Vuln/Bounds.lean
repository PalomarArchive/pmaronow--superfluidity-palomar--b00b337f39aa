module

public import SFLean.W.CC01.Vuln.Trial
public import SFLean.W.LNX048.ConditionalTail
public import SFLean.W.LNX034.Marked

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.CC01.Vuln
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem useful_accessible (p : Parameters) (hp : standing p) (z : Marked p)
    (hz : selected p z) (v : Cell) (i : Row p) (hi : i ∈ retained p z.2)
    (hu : i ∈ usefulLabels p.spatial (D p) p.alpha p.t.val v z.1.2.2) :
    accessible p (expose p z) i (z.1.2.1.val i) := by
  have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
  have huse := (Finset.mem_filter.mp hu).2
  have hcell := (SFLean.Full.W.LNX035.selected_tables hz).2.2 i hi |>.1
  have hcell' : z.1.1.1 i ∈ cell v := by
    simpa only [← (hz.2.1 i).1, pathOf, particle,
      SFLean.Full.Defs.Paths.containerParticlePath, ContinuousMap.coe_mk] using he.1
  have ha : anchor p (expose p z) i = v := SFLean.Full.W.LNX035.cell_unique hcell hcell'
  intro w hw
  rw [ha] at hw
  apply (huse w hw).trans
  rw [Measure.restrict_apply' (SFLean.Full.W.LNX034.cell_borel w)]
  apply measure_mono
  intro u hu
  exact ⟨hu.2.trans (trial_success_le_product p hp z v i hi hz.2.1 u), hu.1⟩

theorem group_subset_retained (p : Parameters) (L : Allocation p) (a : ℕ) (v : ActiveCell p) :
    groupRows p L a v ⊆ retained p L := by
  intro i hi
  apply Finset.mem_biUnion.mpr
  refine ⟨v, Finset.mem_univ _, ?_⟩
  exact List.mem_toFinset.mpr (List.mem_of_mem_drop
    (List.mem_of_mem_take (List.mem_toFinset.mp hi)))

theorem certified_counts (p : Parameters) (hp : standing p) (H : ℝ) (hH : 0 < H)
    (hdet : deterministicSupply p.spatial H p.t.val (D p))
    (halloc : (p.groups : ℝ)*p.perCell ≤ p.spatial.ell*D p/2)
    (s : SlabSample p)
    (hs : ∀ i, pathOf p s i 0 = s.1.1 i ∧ pathOf p s i 1 = s.1.2 (s.2.1.val i))
    (v : Cell) (hc : certificate p.spatial H (D p) p.alpha p.t.val v s.2.2) :
    p.groups*p.perCell ≤ (eligibleRows p s v).card ∧
    9*p.spatial.ell/(20*H) ∈ Icc (0 : ℝ) 1 ∧
    (9*p.spatial.ell/(20*H))*((eligibleRows p s v).card : ℝ) ≤
      (((eligibleRows p s v) ∩ usefulLabels p.spatial (D p) p.alpha p.t.val v s.2.2).card : ℝ) := by
  have hsub := thermal_eligible_rows p hp s hs v
  have h := SFLean.Full.W.LNX048.useful_fraction_from_supply p hp H hH hdet s v
    (fun i => (hs i).1) hc
  have hu : usefulLabels p.spatial (D p) p.alpha p.t.val v s.2.2 ⊆ eligibleRows p s v :=
    fun i hi => hsub ((Finset.mem_filter.mp hi).1)
  have hlo : p.spatial.ell*D p/2 ≤ ((eligibleRows p s v).card : ℝ) :=
    h.1.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hHD : p.spatial.ell*D p/2 ≤ H*D p := hlo.trans h.2.1
  have hD : 0 < D p := by linarith [hp.2.2.2.2.1]
  have hell : 0 < p.spatial.ell := hp.2.1.1.2.1
  have hellH : p.spatial.ell ≤ 2*H := by nlinarith
  refine ⟨?_, ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩, ?_⟩
  · exact_mod_cast halloc.trans hlo
  · simpa only [Finset.inter_eq_right.mpr hu] using h.2.2

theorem conditional_two_group_bound (p : Parameters) (hp : standing p) (H : ℝ) (hH : 0 < H)
    (hdet : deterministicSupply p.spatial H p.t.val (D p))
    (halloc : (p.groups : ℝ)*p.perCell ≤ p.spatial.ell*D p/2)
    (s : SlabSample p) (hs : SFLean.Full.W.LNX034.ordinaryGood p s)
    (T : Finset (ActiveCell p))
    (hc : ∀ v ∈ T, certificate p.spatial H (D p) p.alpha p.t.val v.val s.2.2)
    (a b : ℕ) (ha : a ∈ Finset.Icc 1 p.groups) (hb : b ∈ Finset.Icc 1 p.groups) :
    allocationLaw p s {L | ∀ v ∈ T,
      (((groupRows p L a v) ∩ usefulLabels p.spatial (D p) p.alpha p.t.val v.val s.2.2).card : ℝ)
        < (9*p.spatial.ell/(20*H))*p.perCell/2 ∨
      (((groupRows p L b v) ∩ usefulLabels p.spatial (D p) p.alpha p.t.val v.val s.2.2).card : ℝ)
        < (9*p.spatial.ell/(20*H))*p.perCell/2} ≤
      ENNReal.ofReal ((2*Real.exp (-(9*p.spatial.ell/(20*H))*p.perCell/8))^T.card) := by
  by_cases ht : T.Nonempty
  · obtain ⟨v, hv⟩ := ht
    have hq := (certified_counts p hp H hH hdet halloc s hs.2 v.val (hc v hv)).2.1
    exact SFLean.Full.W.LNX048.allocationLaw_two_group_chernoff p s T a b ha hb
      (fun v => usefulLabels p.spatial (D p) p.alpha p.t.val v.val s.2.2) _ hq
      (fun v hv => (certified_counts p hp H hH hdet halloc s hs.2 v.val (hc v hv)).1)
      (fun v hv => (certified_counts p hp H hH hdet halloc s hs.2 v.val (hc v hv)).2.2)
  · have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    letI := SFLean.Full.W.LNX048.allocationLaw_probability p s
    simp [hT]

theorem vulnerable_mem_measurable (p : Parameters) (mst a : ℕ) (v : ActiveCell p) :
    MeasurableSet {z : Marked p | v.val ∈ vulnerable p mst a z} := by
  have hac (i : Row p) : MeasurableSet {z : Marked p |
      accessible p (expose p z) i (z.1.2.1.val i)} := by
    have he : {z : Marked p | accessible p (expose p z) i (z.1.2.1.val i)} =
        ⋃ j : Row p, {z | z.1.2.1.val i = j} ∩ {z | accessible p (expose p z) i j} := by
      ext z
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun ((SFLean.Full.W.LNX045.measurable_slot p i).comp measurable_fst)
        measurable_const).inter
      ((SFLean.Full.W.LNX044.accessible_measurable p i j).preimage
        (SFLean.Full.W.LNX045.measurable_expose p))
  let P (i : Row p) (z : Marked p) :=
    i ∈ groupRows p z.2 a v ∧ accessible p (expose p z) i (z.1.2.1.val i)
  have hP (i : Row p) : MeasurableSet {z | P i z} :=
    ((SFLean.Full.W.LNX045.measurableSet_allocation p
      {L | i ∈ groupRows p L a v}).preimage measurable_snd).inter (hac i)
  have hc : Measurable (fun z : Marked p => (accessibleCount p z a v : ℝ)) := by
    have he : (fun z : Marked p => (accessibleCount p z a v : ℝ)) =
        fun z => ((Finset.univ.filter (fun i => P i z)).card : ℝ) := by
      funext z
      congr 1
      unfold accessibleCount
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    rw [he]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun i _ => measurable_const.ite (hP i) measurable_const
  have h := measurableSet_lt hc
    (measurable_const : Measurable (fun _ : Marked p => ((mst+2 : ℕ) : ℝ)))
  simpa only [SFLean.Full.W.LNX048.mem_vulnerable_iff, Nat.cast_lt] using h

theorem vulnerable_event_measurable (p : Parameters) (mst a b : ℕ) (A : Finset Cell) :
    MeasurableSet {z : Marked p | A ⊆ vulnerable p mst a z ∪ vulnerable p mst b z} := by
  have he : {z : Marked p | A ⊆ vulnerable p mst a z ∪ vulnerable p mst b z} =
      ⋂ v ∈ A, ⋃ w : ActiveCell p, {z | w.val = v} ∩
        ({z | w.val ∈ vulnerable p mst a z} ∪ {z | w.val ∈ vulnerable p mst b z}) := by
    ext z
    simp only [Finset.subset_iff, Finset.mem_union, mem_setOf_eq, mem_iInter, mem_iUnion,
      mem_inter_iff, mem_union]
    constructor
    · intro hz v hv
      have hm : v ∈ active p := SFLean.Full.W.LNX048.vulnerable_union_subset_active p mst a b z
        (Finset.mem_union.mpr (hz hv))
      exact ⟨⟨v, hm⟩, rfl, hz hv⟩
    · intro hz v hv
      obtain ⟨w, rfl, hw⟩ := hz v hv
      exact hw
  rw [he]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun w => (MeasurableSet.const _).inter
      ((vulnerable_mem_measurable p mst a w).union (vulnerable_mem_measurable p mst b w))

end SFLean.Full.W.CC01.Vuln
