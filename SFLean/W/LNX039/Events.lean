module

public import SFLean.Full.NCRI.LocalNodes
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX039
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_diameterOn (A : Set Time) : Measurable (fun w : Path => diameterOn w A) := by
  apply measurable_of_Iic
  intro c
  by_cases hc : 0 ≤ c
  · have heq : {w : Path | diameterOn w A ≤ c} =
        ⋂ s ∈ A, ⋂ t ∈ A, {w : Path | dist (w s) (w t) ≤ c} := by
      ext w
      simp only [mem_iInter, mem_ofPred_eq]
      constructor
      · intro h s hs t ht
        exact (Metric.dist_le_diam_of_mem
          ((isCompact_univ.image w.continuous).isBounded.subset (image_mono (subset_univ A)))
          (mem_image_of_mem w hs) (mem_image_of_mem w ht)).trans h
      · intro h
        exact Metric.diam_le_of_forall_dist_le hc (by
          rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
          exact h s hs t ht)
    change MeasurableSet {w : Path | diameterOn w A ≤ c}
    rw [heq]
    exact (isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const).measurableSet
  · have heq : {w : Path | diameterOn w A ≤ c} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_le.mpr (lt_of_lt_of_le (lt_of_not_ge hc) Metric.diam_nonneg)
    change MeasurableSet {w : Path | diameterOn w A ≤ c}
    rw [heq]
    exact MeasurableSet.empty

theorem measurable_oscillation (p : Parameters) (k : ℕ) : Measurable (fun w => oscillation p w k) :=
  (measurable_diameterOn (window p k)).div_const _

theorem measurable_halfMinus (p : Parameters) :
    MeasurableSet {z : R3 × Path | halfMinus p z.1 z.2} := by
  classical
  unfold halfMinus
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun (by fun_prop) measurable_fst
  apply MeasurableSet.inter
  · have h : IsClosed {w : Path | ∀ s : Time, s.val ≤ 1/2 → ‖w s-w 0‖ ≤ 20} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
    exact measurable_snd h.measurableSet
  apply MeasurableSet.inter
  · change MeasurableSet {z : R3 × Path | ∀ k ∈ Finset.range (halfMesh p),
        oscillation p z.2 k ≤ D p ^ (1/12 : ℝ)}
    simp only [ofPred_forall]
    exact .iInter fun k => .iInter fun _ =>
      measurableSet_le ((measurable_oscillation p k).comp measurable_snd) measurable_const
  apply MeasurableSet.inter
  · exact measurableSet_le ((Finset.measurable_sum _ fun k _ =>
      (measurable_const.add ((measurable_oscillation p k).comp measurable_snd)).pow_const 3).div_const _) measurable_const
  · exact measurableSet_le ((measurable_diameterOn (firstWindow p)).comp measurable_snd) measurable_const

theorem measurable_halfPlus (p : Parameters) :
    MeasurableSet {z : R3 × Path | halfPlus p z.1 z.2} := by
  classical
  unfold halfPlus
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun (by fun_prop) measurable_fst
  apply MeasurableSet.inter
  · have h : IsClosed {w : Path | ∀ s : Time, 1/2 ≤ s.val → ‖w s-w 1‖ ≤ 20} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
    exact measurable_snd h.measurableSet
  apply MeasurableSet.inter
  · change MeasurableSet {z : R3 × Path | ∀ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p),
        oscillation p z.2 k ≤ D p ^ (1/12 : ℝ)}
    simp only [ofPred_forall]
    exact .iInter fun k => .iInter fun _ =>
      measurableSet_le ((measurable_oscillation p k).comp measurable_snd) measurable_const
  apply MeasurableSet.inter
  · exact measurableSet_le ((Finset.measurable_sum _ fun k _ =>
      (measurable_const.add ((measurable_oscillation p k).comp measurable_snd)).pow_const 3).div_const _) measurable_const
  · exact measurableSet_le ((measurable_diameterOn (lastWindow p)).comp measurable_snd) measurable_const

theorem measurable_path_separation (a : ℝ) :
    MeasurableSet {z : Path × Path | ∀ t : Time, a < dist (z.1 t) (z.2 t)} := by
  have hc : IsClosed {z : (Path × Path) × Time | dist (z.1.1 z.2) (z.1.2 z.2) ≤ a} :=
    isClosed_le (by fun_prop) continuous_const
  have heq : {z : Path × Path | ∀ t : Time, a < dist (z.1 t) (z.2 t)} =
      (Prod.fst '' {z : (Path × Path) × Time | dist (z.1.1 z.2) (z.1.2 z.2) ≤ a})ᶜ := by
    ext z
    simp [not_le]
  rw [heq]
  exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl.measurableSet

theorem measurable_frozenPath (p : Parameters) (i : Row p) : Measurable (fun E => frozenPath p E i) := by
  let f : Unit ⊕ (Row p × Path) → Path := Sum.elim (fun _ => ContinuousMap.const Time 0) Prod.snd
  have hf : Measurable f := measurable_fun_sum measurable_const measurable_snd
  have hx : Measurable (fun E : Exposed p => E.2.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd.snd
  convert hf.comp hx using 1
  funext E
  cases h : E.2.2.2 i with
  | inl u => simp [frozenPath, Function.comp_def, f, h]
  | inr jw => rcases jw with ⟨j, w⟩; simp [frozenPath, Function.comp_def, f, h]

theorem measurable_frozen_flag (p : Parameters) (i : Row p) :
    MeasurableSet {E : Exposed p | (E.2.2.2 i).isRight} := by
  have h : MeasurableSet {x : Unit ⊕ (Row p × Path) | x.isRight} := by
    rw [measurableSet_sum_iff]
    simp
  have hx : Measurable (fun E : Exposed p => E.2.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd.snd
  exact hx h

theorem measurable_avoidsFrozen (p : Parameters) :
    MeasurableSet {z : Exposed p × Path | avoidsFrozen p z.1 z.2} := by
  have heq : {z : Exposed p × Path | avoidsFrozen p z.1 z.2} =
      ⋂ k : Row p, {z | (z.1.2.2.2 k).isRight →
        ∀ t : Time, r p < dist (z.2 t) (frozenPath p z.1 k t)} := by
    ext z
    simp only [avoidsFrozen, mem_ofPred_eq, mem_iInter]
    apply forall_congr'
    intro k
    cases h : z.1.2.2.2 k with
    | inl u => simp [frozenPath, h]
    | inr jw => rcases jw with ⟨j, w⟩; simp [frozenPath, h]
  rw [heq]
  apply MeasurableSet.iInter
  intro k
  simp only [imp_iff_not_or, ofPred_or]
  exact ((measurable_fst (measurable_frozen_flag p k)).compl).union
    ((measurable_snd.prodMk ((measurable_frozenPath p k).comp measurable_fst))
      (measurable_path_separation (r p)))

theorem measurable_permitted (p : Parameters) (i j : Row p) :
    MeasurableSet {z : Exposed p × Path | z.2 ∈ permitted p z.1 i j} := by
  exact (((measurable_pi_apply i).comp measurable_fst.fst.fst).prodMk measurable_snd
      (measurable_halfMinus p)).inter
    ((((measurable_pi_apply j).comp measurable_fst.fst.snd).prodMk measurable_snd
      (measurable_halfPlus p)).inter (measurable_avoidsFrozen p))

theorem labelList_countable (p : Parameters) : Countable (LabelList p) :=
  Function.Injective.countable (f := LabelList.entries) (by rintro ⟨a⟩ ⟨b⟩ h; cases h; rfl)

theorem measurable_rows_mem (p : Parameters) (i : Row p) :
    MeasurableSet {E : Exposed p | i ∈ rows p E} := by
  letI := labelList_countable p
  exact measurable_snd.snd.fst ((to_countable {L : Allocation p | i ∈ retained p L}).measurableSet)

theorem measurable_anchor (p : Parameters) (i : Row p) : Measurable (fun E => anchor p E i) := by
  letI := labelList_countable p
  let f (L : Allocation p) : Cell :=
    if h : ∃ v : ActiveCell p, i ∈ (L v).entries then h.choose.val else fun _ => 0
  exact (measurable_of_countable f).comp measurable_snd.snd.fst

theorem measurable_matchesFrozen (p : Parameters) (π : Equiv.Perm (Row p)) :
    MeasurableSet {E : Exposed p | matchesFrozen p E π} := by
  have heq : {E : Exposed p | matchesFrozen p E π} =
      ⋂ i : Row p, {E | (E.2.2.2 i).elim (fun _ => True) (fun jw => π i = jw.1)} := by
    ext E
    simp only [matchesFrozen, mem_ofPred_eq, mem_iInter]
    apply forall_congr'
    intro i
    cases h : E.2.2.2 i with
    | inl u => simp
    | inr jw => rcases jw with ⟨j, w⟩; simp
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  apply ((measurable_pi_apply i).comp measurable_snd.snd.snd)
  change MeasurableSet {x : Unit ⊕ (Row p × Path) |
    x.elim (fun _ => True) (fun jw => π i = jw.1)}
  rw [measurableSet_sum_iff]
  exact ⟨MeasurableSet.univ, measurableSet_eq_fun measurable_const measurable_fst⟩

theorem measurableSet_imp {X : Type*} [MeasurableSpace X] {P Q : X → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  convert hP.compl.union hQ using 1
  ext x
  simp [imp_iff_not_or]

theorem measurable_pairCheck (p : Parameters) :
    MeasurableSet {z : Exposed p × (Row p → Path) | pairCheck p z.1 z.2} := by
  classical
  change MeasurableSet {z : Exposed p × (Row p → Path) |
    ∀ i ∈ rows p z.1, ∀ k ∈ rows p z.1, i < k →
    cellDistance (anchor p z.1 i) (anchor p z.1 k) ≤ 123 →
      ∀ s : Time, r p < dist (z.2 i s) (z.2 k s)}
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply measurableSet_imp (measurable_fst (measurable_rows_mem p i))
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  apply measurableSet_imp (measurable_fst (measurable_rows_mem p k))
  apply measurableSet_imp (by by_cases h : i < k <;> simp [h])
  apply measurableSet_imp
  · have hc : Measurable (fun z : Cell × Cell => cellDistance z.1 z.2) :=
      measurable_of_countable _
    have hm := hc.comp ((measurable_anchor p i).prodMk (measurable_anchor p k))
    exact measurable_fst (measurableSet_le hm measurable_const)
  · have hz : Measurable (fun z : Exposed p × (Row p → Path) => (z.2 i, z.2 k)) :=
      ((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
    exact hz (measurable_path_separation (r p))

end SFLean.Full.W.LNX039
