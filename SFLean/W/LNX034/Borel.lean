module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX034
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem diameterOn_measurable (A : Set Time) : Measurable (fun z : Path => diameterOn z A) := by
  apply measurable_of_Iic
  intro a
  by_cases ha : 0 ≤ a
  · have he : {z : Path | diameterOn z A ≤ a} =
        ⋂ u ∈ A, ⋂ v ∈ A, {z : Path | dist (z u) (z v) ≤ a} := by
      ext z
      simp only [mem_setOf_eq, mem_iInter]
      constructor
      · intro hz u hu v hv
        exact (Metric.dist_le_diam_of_mem
          ((isCompact_range z.continuous).isBounded.subset (image_subset_range _ _))
          (mem_image_of_mem z hu) (mem_image_of_mem z hv)).trans hz
      · intro hz
        exact Metric.diam_le_of_forall_dist_le ha (by
          rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
          exact hz u hu v hv)
    change MeasurableSet {z : Path | diameterOn z A ≤ a}
    rw [he]
    exact (isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun v =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).measurableSet
  · have he : {z : Path | diameterOn z A ≤ a} = ∅ := by
      ext z
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      exact (lt_of_not_ge ha).trans_le Metric.diam_nonneg
    change MeasurableSet {z : Path | diameterOn z A ≤ a}
    rw [he]
    exact MeasurableSet.empty

theorem halfMinus_borel (p : Parameters) :
    MeasurableSet {z : R3 × Path | halfMinus p z.1 z.2} := by
  have hrange : IsClosed {z : R3 × Path |
      ∀ s : Time, s.val ≤ 1/2 → ‖z.2 s-z.2 0‖ ≤ 20} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have ho (k : ℕ) : Measurable (fun z : R3 × Path => oscillation p z.2 k) :=
    ((diameterOn_measurable (window p k)).comp measurable_snd).div_const _
  have hsum : Measurable (fun z : R3 × Path =>
      (∑ k ∈ Finset.range (halfMesh p), (1+oscillation p z.2 k)^3)/(halfMesh p : ℝ)) :=
    (Finset.measurable_sum _ fun k _ => (measurable_const.add (ho k)).pow_const 3).div_const _
  have hosc : MeasurableSet {z : R3 × Path | ∀ k ∈ Finset.range (halfMesh p),
      oscillation p z.2 k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (ho k) measurable_const
  exact (measurableSet_eq_fun (by fun_prop) measurable_fst).inter
    (hrange.measurableSet.inter (hosc.inter
      ((measurableSet_le hsum measurable_const).inter
        (measurableSet_le ((diameterOn_measurable (firstWindow p)).comp measurable_snd)
          measurable_const))))

theorem halfPlus_borel (p : Parameters) :
    MeasurableSet {z : R3 × Path | halfPlus p z.1 z.2} := by
  have hrange : IsClosed {z : R3 × Path |
      ∀ s : Time, 1/2 ≤ s.val → ‖z.2 s-z.2 1‖ ≤ 20} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have ho (k : ℕ) : Measurable (fun z : R3 × Path => oscillation p z.2 k) :=
    ((diameterOn_measurable (window p k)).comp measurable_snd).div_const _
  have hsum : Measurable (fun z : R3 × Path =>
      (∑ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p), (1+oscillation p z.2 k)^3)/
        (halfMesh p : ℝ)) :=
    (Finset.measurable_sum _ fun k _ => (measurable_const.add (ho k)).pow_const 3).div_const _
  have hosc : MeasurableSet {z : R3 × Path | ∀ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p),
      oscillation p z.2 k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (ho k) measurable_const
  exact (measurableSet_eq_fun (by fun_prop) measurable_fst).inter
    (hrange.measurableSet.inter (hosc.inter
      ((measurableSet_le hsum measurable_const).inter
        (measurableSet_le ((diameterOn_measurable (lastWindow p)).comp measurable_snd)
          measurable_const))))

theorem pathOf_continuous (p : Parameters) (i : Row p) : Continuous (fun s => pathOf p s i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : SlabSample p × Time => z.1.2.2 z.2 i)
  fun_prop

theorem eligible_borel (p : Parameters) (i : Row p) :
    MeasurableSet {s : SlabSample p | Local.eligible p s i} := by
  have hslot : Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
    have hm : Measurable (fun z : SFLean.Full.Defs.Paths.PermCode p.N × Cuts p =>
        z.2.2 (z.1.val i)) :=
      measurable_from_prod_countable_right fun σ =>
        (measurable_pi_apply (σ.val i)).comp measurable_snd
    exact hm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have hs (j : Row p) : MeasurableSet {s : SlabSample p | j ≠ s.2.1.val i →
      closeScale p.spatial (D p) < dist (s.1.2 (s.2.1.val i)) (s.1.2 j)} := by
    simp only [ne_eq, imp_iff_not_or, not_not, setOf_or]
    apply MeasurableSet.union
    · exact measurableSet_eq_fun measurable_const
        ((measurable_of_finite (fun σ : SFLean.Full.Defs.Paths.PermCode p.N => σ.val i)).comp
          (measurable_fst.comp measurable_snd))
    · exact measurableSet_lt measurable_const (hslot.dist (by fun_prop))
  have hstart : MeasurableSet {s : SlabSample p | ∀ k, k ≠ i →
      closeScale p.spatial (D p) < dist (s.1.1 i) (s.1.1 k)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (by fun_prop)
  have hend : MeasurableSet {s : SlabSample p | ∀ j, j ≠ s.2.1.val i →
      closeScale p.spatial (D p) < dist (s.1.2 (s.2.1.val i)) (s.1.2 j)} := by
    simpa only [setOf_forall] using MeasurableSet.iInter hs
  exact hstart.inter
    (hend.inter
      (((halfMinus_borel p).preimage
        ((by fun_prop : Measurable (fun s : SlabSample p => s.1.1 i)).prodMk
          (pathOf_continuous p i).measurable)).inter
        ((halfPlus_borel p).preimage (hslot.prodMk (pathOf_continuous p i).measurable))))

end SFLean.Full.W.LNX034
