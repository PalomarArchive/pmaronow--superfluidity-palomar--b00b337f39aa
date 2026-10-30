module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX035
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurable_forall_event {X : Type*} {I : Sort*} [MeasurableSpace X] [Countable I]
    {P : I → X → Prop} (h : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∀ i, P i x} :=
  (Measurable.forall fun i => measurableSet_setOfPred.mp (h i)).setOf

theorem isClosed_diameter_le (A : Set Time) (c : ℝ) :
    IsClosed {z : Path | diameterOn z A ≤ c} := by
  by_cases hc : 0 ≤ c
  · have heq : {z : Path | diameterOn z A ≤ c} =
        {z : Path | ∀ s ∈ A, ∀ t ∈ A, dist (z s) (z t) ≤ c} := by
      ext z
      constructor
      · intro h s hs t ht
        exact (Metric.dist_le_diam_of_mem
          ((isCompact_range z.continuous).isBounded.subset (image_subset_range _ _))
          (mem_image_of_mem z hs) (mem_image_of_mem z ht)).trans h
      · intro h
        exact Metric.diam_le_of_forall_dist_le hc (by
          rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
          exact h s hs t ht)
    rw [heq]
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
  · have heq : {z : Path | diameterOn z A ≤ c} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_le.mpr ((lt_of_not_ge hc).trans_le Metric.diam_nonneg)
    rw [heq]
    exact isClosed_empty

theorem measurable_diameterOn (A : Set Time) : Measurable (fun z : Path => diameterOn z A) :=
  measurable_of_Iic fun c => (isClosed_diameter_le A c).measurableSet

theorem half_events (p : Parameters) :
    MeasurableSet {z : R3 × Path | halfMinus p z.1 z.2} ∧
    MeasurableSet {z : R3 × Path | halfPlus p z.1 z.2} := by
  have ho (k : ℕ) : Measurable (fun z : R3 × Path => oscillation p z.2 k) :=
    ((measurable_diameterOn (window p k)).comp measurable_snd).div_const _
  have hd (A : Set Time) : Measurable (fun z : R3 × Path => diameterOn z.2 A) :=
    (measurable_diameterOn A).comp measurable_snd
  constructor
  · unfold halfMinus
    refine (isClosed_eq (by fun_prop) continuous_fst).measurableSet.inter ?_
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
    · have hclosed : IsClosed {z : R3 × Path |
          ∀ s : Time, s.val ≤ 1/2 → ‖z.2 s-z.2 0‖ ≤ 20} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun s => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) continuous_const
      exact hclosed.measurableSet
    · apply measurable_forall_event
      intro k
      apply measurable_forall_event
      intro _
      exact measurableSet_le (ho k) measurable_const
    · exact measurableSet_le
        ((Finset.measurable_sum _ fun k _ => (measurable_const.add (ho k)).pow_const 3).div_const _)
        measurable_const
    · exact measurableSet_le (hd _) measurable_const
  · unfold halfPlus
    refine (isClosed_eq (by fun_prop) continuous_fst).measurableSet.inter ?_
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
    · have hclosed : IsClosed {z : R3 × Path |
          ∀ s : Time, 1/2 ≤ s.val → ‖z.2 s-z.2 1‖ ≤ 20} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun s => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) continuous_const
      exact hclosed.measurableSet
    · apply measurable_forall_event
      intro k
      apply measurable_forall_event
      intro _
      exact measurableSet_le (ho k) measurable_const
    · exact measurableSet_le
        ((Finset.measurable_sum _ fun k _ => (measurable_const.add (ho k)).pow_const 3).div_const _)
        measurable_const
    · exact measurableSet_le (hd _) measurable_const

theorem measurable_pathOf (p : Parameters) (i : Row p) : Measurable (fun s => pathOf p s i) := by
  have hp : Continuous (fun x : ConfigurationPath p.N => particle x i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : ConfigurationPath p.N × Time => q.1 q.2 i)
    fun_prop
  exact hp.measurable.comp measurable_snd.snd

theorem measurable_terminal (p : Parameters) (i : Row p) :
    Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
  have h : Measurable (fun q : (Row p → R3) × Row p => q.1 q.2) := by
    apply measurable_from_prod_countable_left
    intro j
    exact measurable_pi_apply j
  exact h.comp (measurable_fst.snd.prodMk
    ((measurable_of_finite (fun π : SFLean.Full.Defs.Paths.PermCode p.N => π.val i)).comp
      measurable_snd.fst))

theorem eligibility_borel (p : Parameters) (i : Row p) :
    MeasurableSet {s : SlabSample p | eligible p s i} := by
  unfold SFLean.Full.NCRI.Local.eligible
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · apply measurable_forall_event
    intro k
    apply measurable_forall_event
    intro _
    exact measurableSet_lt measurable_const (by fun_prop)
  · apply measurable_forall_event
    intro j
    have heq : MeasurableSet {s : SlabSample p | j = s.2.1.val i} :=
      ((measurable_of_finite (fun π : SFLean.Full.Defs.Paths.PermCode p.N => π.val i)).comp
        measurable_snd.fst) (measurableSet_singleton j)
    exact heq.compl.himp
      (measurableSet_lt measurable_const ((measurable_terminal p i).dist (by fun_prop)))
  · exact (half_events p).1.preimage
      (((measurable_pi_apply i).comp measurable_fst.fst).prodMk (measurable_pathOf p i))
  · exact (half_events p).2.preimage
      ((measurable_terminal p i).prodMk (measurable_pathOf p i))

end SFLean.Full.W.LNX035
