module

public import SFLean.Full.NCRI.LocalNodes
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX042
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_diameterOn (A : Set Time) :
    Measurable (fun w : Path => diameterOn w A) := by
  have h : LowerSemicontinuous
      (fun w : Path => ⨆ s ∈ A, ⨆ t ∈ A, edist (w s) (w t)) :=
    lowerSemicontinuous_iSup fun s => lowerSemicontinuous_iSup fun _ =>
      lowerSemicontinuous_iSup fun t => lowerSemicontinuous_iSup fun _ =>
        (by fun_prop : Continuous (fun w : Path => edist (w s) (w t))).lowerSemicontinuous
  have heq (w : Path) : Metric.ediam (w '' A) =
      ⨆ s ∈ A, ⨆ t ∈ A, edist (w s) (w t) := by
    apply le_antisymm
    · apply Metric.ediam_image_le_iff.mpr
      intro s hs t ht
      exact le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))
    · simp only [iSup_le_iff]
      intro s hs t ht
      exact Metric.edist_le_ediam_of_mem ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  change Measurable (fun w : Path => (Metric.ediam (w '' A)).toReal)
  simp_rw [heq]
  exact h.measurable.ennreal_toReal

theorem measurable_oscillation (p : Parameters) (k : ℕ) :
    Measurable (fun w : Path => oscillation p w k) :=
  (measurable_diameterOn (window p k)).div_const _

theorem halfMinus_borel (p : Parameters) :
    MeasurableSet {z : R3 × Path | halfMinus p z.1 z.2} := by
  have hb : IsClosed {w : Path | ∀ s : Time, s.val ≤ 1/2 → ‖w s-w 0‖ ≤ 20} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have hm : Measurable (fun w : Path =>
      (∑ k ∈ Finset.range (halfMesh p), (1+oscillation p w k)^3)/(halfMesh p : ℝ)) := by
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_const.add (measurable_oscillation p k)).pow_const _
  have hmesh : MeasurableSet {z : R3 × Path | ∀ k ∈ Finset.range (halfMesh p),
      oscillation p z.2 k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_oscillation p k).comp measurable_snd) measurable_const
  unfold halfMinus
  exact (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd)
    measurable_fst).inter ((hb.measurableSet.preimage measurable_snd).inter
      (hmesh.inter
        ((measurableSet_le (hm.comp measurable_snd) measurable_const).inter
          (measurableSet_le ((measurable_diameterOn (firstWindow p)).comp measurable_snd)
            measurable_const))))

theorem halfPlus_borel (p : Parameters) :
    MeasurableSet {z : R3 × Path | halfPlus p z.1 z.2} := by
  have hb : IsClosed {w : Path | ∀ s : Time, 1/2 ≤ s.val → ‖w s-w 1‖ ≤ 20} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have hm : Measurable (fun w : Path =>
      (∑ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p), (1+oscillation p w k)^3)/
        (halfMesh p : ℝ)) := by
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_const.add (measurable_oscillation p k)).pow_const _
  have hmesh : MeasurableSet {z : R3 × Path |
      ∀ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p),
        oscillation p z.2 k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_oscillation p k).comp measurable_snd) measurable_const
  unfold halfPlus
  exact (measurableSet_eq_fun ((ContinuousMap.measurable_eval 1).comp measurable_snd)
    measurable_fst).inter ((hb.measurableSet.preimage measurable_snd).inter
      (hmesh.inter
        ((measurableSet_le (hm.comp measurable_snd) measurable_const).inter
          (measurableSet_le ((measurable_diameterOn (lastWindow p)).comp measurable_snd)
            measurable_const))))

theorem path_separation_borel (r : ℝ) :
    MeasurableSet {z : Path × Path | ∀ s : Time, r < dist (z.1 s) (z.2 s)} := by
  have hclosed : IsClosed {z : (Path × Path) × Time |
      dist (z.1.1 z.2) (z.1.2 z.2) ≤ r} :=
    isClosed_le (by fun_prop) continuous_const
  have himage := isClosedMap_fst_of_compactSpace _ hclosed
  convert himage.isOpen_compl.measurableSet using 1
  ext z
  change (∀ s : Time, r < dist (z.1 s) (z.2 s)) ↔
    z ∉ Prod.fst '' {q : (Path × Path) × Time | dist (q.1.1 q.2) (q.1.2 q.2) ≤ r}
  constructor
  · rintro h ⟨⟨q, s⟩, hq, rfl⟩
    exact (h s).not_ge hq
  · intro h s
    by_contra hs
    exact h ⟨(z,s), le_of_not_gt hs, rfl⟩

theorem measurable_frozenPath (p : Parameters) (i : Row p) :
    Measurable (frozenPath p · i) := by
  have h : Measurable ((Sum.elim (fun _ : Unit => ContinuousMap.const Time (0 : R3))
      (fun z : Row p × Path => z.2)) ∘ (fun E : Exposed p => E.2.2.2 i)) :=
    (Measurable.sumElim measurable_const measurable_snd).comp
      ((measurable_pi_apply i).comp measurable_snd.snd.snd)
  convert h using 1
  funext E
  cases he : E.2.2.2 i with
  | inl u => simp [frozenPath, he]
  | inr jw => rcases jw with ⟨j,w⟩; simp [frozenPath, he]

theorem measurable_frozenFlag (p : Parameters) (i : Row p) :
    Measurable (fun E : Exposed p => (E.2.2.2 i).isLeft) := by
  have h : Measurable ((Sum.elim (fun _ : Unit => true)
      (fun _ : Row p × Path => false)) ∘ (fun E : Exposed p => E.2.2.2 i)) :=
    (Measurable.sumElim measurable_const measurable_const).comp
      ((measurable_pi_apply i).comp measurable_snd.snd.snd)
  convert h using 1
  funext E
  cases he : E.2.2.2 i <;> simp [he]

theorem avoidsFrozen_borel (p : Parameters) :
    MeasurableSet {z : Exposed p × Path | avoidsFrozen p z.1 z.2} := by
  have heq : {z : Exposed p × Path | avoidsFrozen p z.1 z.2} =
      {z | ∀ k, (z.1.2.2.2 k).isLeft = true ∨
        ∀ s : Time, r p < dist (z.2 s) (frozenPath p z.1 k s)} := by
    ext z
    simp only [mem_setOf_eq, avoidsFrozen]
    constructor
    · intro h k
      cases hk : z.1.2.2.2 k with
      | inl u => exact Or.inl rfl
      | inr jw => exact Or.inr (by simpa [frozenPath, hk] using h k jw.1 jw.2 hk)
    · intro h k j w hk
      simpa [frozenPath, hk] using h k
  rw [heq]
  have hflag (k : Row p) : MeasurableSet {z : Exposed p × Path |
      (z.1.2.2.2 k).isLeft = true} :=
    measurableSet_eq_fun ((measurable_frozenFlag p k).comp measurable_fst) measurable_const
  have hsep (k : Row p) : MeasurableSet {z : Exposed p × Path |
      ∀ s : Time, r p < dist (z.2 s) (frozenPath p z.1 k s)} := by
    have hf : Measurable (fun z : Exposed p × Path => (z.2, frozenPath p z.1 k)) :=
      measurable_snd.prodMk ((measurable_frozenPath p k).comp measurable_fst)
    convert (path_separation_borel (r p)).preimage hf using 1
    rfl
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun k => (hflag k).union (hsep k)

theorem permitted_borel (p : Parameters) (i j : Row p) :
    MeasurableSet {z : Exposed p × Path | z.2 ∈ permitted p z.1 i j} := by
  exact ((halfMinus_borel p).preimage
    (((measurable_pi_apply i).comp measurable_fst.fst.fst).prodMk measurable_snd)).inter
    (((halfPlus_borel p).preimage
      (((measurable_pi_apply j).comp measurable_fst.fst.snd).prodMk measurable_snd)).inter
      (avoidsFrozen_borel p))

theorem measurable_from_allocation (p : Parameters) {X : Type*} [MeasurableSpace X]
    (f : Allocation p → X) : Measurable f := by
  letI : Countable (LabelList p) := Function.Injective.countable (f := LabelList.entries)
    (by rintro ⟨a⟩ ⟨b⟩ h; cases h; rfl)
  exact measurable_of_countable f

theorem rows_mem_borel (p : Parameters) (i : Row p) :
    MeasurableSet {E : Exposed p | i ∈ rows p E} := by
  convert
    ((measurable_from_allocation p (fun L => decide (i ∈ retained p L))).comp
      (measurable_snd.snd.fst : Measurable (fun E : Exposed p => E.2.2.1)))
        (measurableSet_singleton true) using 1
  ext E
  simp [rows]

theorem measurable_anchor (p : Parameters) (i : Row p) :
    Measurable (fun E : Exposed p => anchor p E i) := by
  exact (measurable_from_allocation p (fun L : Allocation p =>
    if h : ∃ v : ActiveCell p, i ∈ (L v).entries then h.choose.val else fun _ => 0)).comp
      measurable_snd.snd.fst

end SFLean.Full.W.LNX042
