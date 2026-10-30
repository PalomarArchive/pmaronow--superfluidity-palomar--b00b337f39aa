module

public import SFLean.Full.NCRI.LocalNodes
public import SFLean.W.PATH008.KernelMeasurable

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX045

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem isClosed_diameterOn_le (A : Set Time) (c : ℝ) :
    IsClosed {z : Path | diameterOn z A ≤ c} := by
  by_cases hc : 0 ≤ c
  · have he : {z : Path | diameterOn z A ≤ c} =
        ⋂ (s : Time) (_ : s ∈ A) (t : Time) (_ : t ∈ A),
          {z : Path | dist (z s) (z t) ≤ c} := by
      ext z
      simp only [mem_setOf_eq, mem_iInter]
      constructor
      · intro hz s hs t ht
        exact Metric.dist_le_diam_of_mem
          ((isCompact_range z.continuous).isBounded.subset (image_subset_range _ _))
          (mem_image_of_mem z hs) (mem_image_of_mem z ht) |>.trans hz
      · intro hz
        exact Metric.diam_le_of_forall_dist_le hc
          (by rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩; exact hz s hs t ht)
    rw [he]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
  · have he : {z : Path | diameterOn z A ≤ c} = ∅ := by
      ext z
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact not_le_of_gt (lt_of_lt_of_le (lt_of_not_ge hc) Metric.diam_nonneg)
    rw [he]
    exact isClosed_empty

theorem measurable_diameterOn (A : Set Time) : Measurable (fun z : Path => diameterOn z A) :=
  measurable_of_Iic fun c => (isClosed_diameterOn_le A c).measurableSet

theorem measurable_oscillation (p : Parameters) (k : ℕ) :
    Measurable (fun z : Path => oscillation p z k) :=
  (measurable_diameterOn (window p k)).div_const _

theorem isClosed_halfRange (A : Set Time) (t : Time) (c : ℝ) :
    IsClosed {z : Path | ∀ s ∈ A, ‖z s - z t‖ ≤ c} := by
  simp only [setOf_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem measurableSet_meshRegular (p : Parameters) (F : Finset ℕ) :
    MeasurableSet {z : Path |
      (∀ k ∈ F, oscillation p z k ≤ D p ^ (1/12 : ℝ)) ∧
      (∑ k ∈ F, (1+oscillation p z k)^3)/(halfMesh p : ℝ) ≤ 2*p.spatial.Creg} := by
  have hosc := measurable_oscillation p
  have h1 : MeasurableSet {z : Path | ∀ k ∈ F,
      oscillation p z k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (hosc k) measurable_const
  have h2 : MeasurableSet {z : Path |
      (∑ k ∈ F, (1+oscillation p z k)^3)/(halfMesh p : ℝ) ≤ 2*p.spatial.Creg} := by
    apply measurableSet_le _ measurable_const
    fun_prop
  exact h1.inter h2

theorem measurableSet_halfMinus (p : Parameters) :
    MeasurableSet {z : R3 × Path | halfMinus p z.1 z.2} := by
  have h1 : MeasurableSet {z : R3 × Path | z.2 0 = z.1} :=
    measurableSet_eq_fun (by fun_prop) measurable_fst
  have h2 := (isClosed_halfRange {s : Time | s.val ≤ 1/2} 0 20).measurableSet.preimage
    (measurable_snd : Measurable (Prod.snd : R3 × Path → Path))
  have h3 := (measurableSet_meshRegular p (Finset.range (halfMesh p))).preimage
    (measurable_snd : Measurable (Prod.snd : R3 × Path → Path))
  have h4 : MeasurableSet {z : R3 × Path |
      diameterOn z.2 (firstWindow p) ≤ closeScale p.spatial (D p)/8} :=
    measurableSet_le ((measurable_diameterOn _).comp measurable_snd) measurable_const
  convert h1.inter (h2.inter (h3.inter h4)) using 1 <;>
    ext z <;> simp only [halfMinus, mem_inter_iff, mem_preimage, mem_setOf_eq] <;> tauto

theorem measurableSet_halfPlus (p : Parameters) :
    MeasurableSet {z : R3 × Path | halfPlus p z.1 z.2} := by
  have h1 : MeasurableSet {z : R3 × Path | z.2 1 = z.1} :=
    measurableSet_eq_fun (by fun_prop) measurable_fst
  have h2 := (isClosed_halfRange {s : Time | 1/2 ≤ s.val} 1 20).measurableSet.preimage
    (measurable_snd : Measurable (Prod.snd : R3 × Path → Path))
  have h3 := (measurableSet_meshRegular p (Finset.Ico (halfMesh p) (2*halfMesh p))).preimage
    (measurable_snd : Measurable (Prod.snd : R3 × Path → Path))
  have h4 : MeasurableSet {z : R3 × Path |
      diameterOn z.2 (lastWindow p) ≤ closeScale p.spatial (D p)/8} :=
    measurableSet_le ((measurable_diameterOn _).comp measurable_snd) measurable_const
  convert h1.inter (h2.inter (h3.inter h4)) using 1 <;>
    ext z <;> simp only [halfPlus, mem_inter_iff, mem_preimage, mem_setOf_eq] <;> tauto

theorem measurable_allocation_function (p : Parameters) {X : Type*} [MeasurableSpace X]
    (f : Allocation p → X) : Measurable f := by
  let : Countable (LabelList p) := Function.Injective.countable (f := LabelList.entries)
    (by intro a b h; cases a; cases b; cases h; rfl)
  exact measurable_of_countable f

theorem isOpen_avoid (r : ℝ) :
    IsOpen {z : Path × Path | ∀ s : Time, r < dist (z.1 s) (z.2 s)} := by
  let f : Path × Path → C(Time, ℝ) := fun z =>
    ⟨fun s => dist (z.1 s) (z.2 s), by fun_prop⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (Path × Path) × Time => dist (z.1.1 z.2) (z.1.2 z.2))
    fun_prop
  convert (ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) isCompact_univ (isOpen_Ioi :
    IsOpen (Ioi r))).preimage hf using 1
  ext z
  simp [f, mapsTo_univ_iff]

theorem measurableSet_all_avoid {X : Type*} [MeasurableSpace X]
    {a b : X → Path} (ha : Measurable a) (hb : Measurable b) (r : ℝ) :
    MeasurableSet {z | ∀ s : Time, r < dist (a z s) (b z s)} := by
  convert (isOpen_avoid r).measurableSet.preimage (ha.prodMk hb) using 1
  ext z
  rfl

theorem measurable_frozenPath (p : Parameters) (k : Row p) :
    Measurable (fun E : Exposed p => frozenPath p E k) := by
  have hm : Measurable (fun E : Exposed p => E.2.2.2 k) :=
    (measurable_pi_apply k).comp measurable_snd.snd.snd
  have h := (Measurable.sumElim
    (measurable_const : Measurable (fun _ : Unit => ContinuousMap.const Time (0 : R3)))
    (measurable_snd : Measurable (Prod.snd : Row p × Path → Path))).comp hm
  convert h using 1
  funext E
  dsimp only [Function.comp_apply, frozenPath]
  cases E.2.2.2 k with
  | inl a => rfl
  | inr a => cases a; rfl

theorem avoidsFrozen_iff (p : Parameters) (E : Exposed p) (w : Path) :
    avoidsFrozen p E w ↔ ∀ k,
      E.2.2.2 k = Sum.inl () ∨ ∀ s : Time, r p < dist (w s) (frozenPath p E k s) := by
  constructor
  · intro h k
    cases he : E.2.2.2 k with
    | inl a => exact Or.inl (by cases a; rfl)
    | inr a =>
      exact Or.inr (by simpa only [frozenPath, he] using h k a.1 a.2 he)
  · intro h k j z he
    have hk := h k
    simpa only [he, Sum.inr_ne_inl, false_or, frozenPath] using hk

theorem measurableSet_unit_inl {X : Type*} [MeasurableSpace X] :
    MeasurableSet {a : Unit ⊕ X | a = Sum.inl ()} := by
  have he : {a : Unit ⊕ X | a = Sum.inl ()} = range Sum.inl := by
    ext a
    simp only [mem_setOf_eq, mem_range]
    constructor
    · intro h; exact ⟨(), h.symm⟩
    · rintro ⟨b, hb⟩; cases b; exact hb.symm
  rw [he]
  exact measurableSet_range_inl

theorem measurableSet_avoidsFrozen (p : Parameters) :
    MeasurableSet {z : Exposed p × Path | avoidsFrozen p z.1 z.2} := by
  simp only [avoidsFrozen_iff, setOf_forall]
  apply MeasurableSet.iInter
  intro k
  have hm : Measurable (fun z : Exposed p × Path => z.1.2.2.2 k) :=
    (measurable_pi_apply k).comp measurable_fst.snd.snd.snd
  have hi : MeasurableSet {z : Exposed p × Path | z.1.2.2.2 k = Sum.inl ()} :=
    measurableSet_unit_inl.preimage hm
  have hc := measurableSet_all_avoid
    (measurable_snd : Measurable (Prod.snd : Exposed p × Path → Path))
    ((measurable_frozenPath p k).comp measurable_fst) (r p)
  exact hi.union hc

theorem measurableSet_permitted (p : Parameters) (i j : Row p) :
    MeasurableSet {z : Exposed p × Path | z.2 ∈ permitted p z.1 i j} := by
  exact ((measurableSet_halfMinus p).preimage
      (((measurable_pi_apply i).comp measurable_fst.fst.fst).prodMk measurable_snd)).inter
    (((measurableSet_halfPlus p).preimage
      (((measurable_pi_apply j).comp measurable_fst.fst.snd).prodMk measurable_snd)).inter
        (measurableSet_avoidsFrozen p))

theorem halfBorel : SFLean.Full.NCRI.Local.HalfBorelStatement := by
  intro p _
  exact ⟨measurableSet_halfMinus p, measurableSet_halfPlus p, measurableSet_permitted p⟩

theorem measurableSet_allocation (p : Parameters) (A : Set (Allocation p)) :
    MeasurableSet A := by
  let : Countable (LabelList p) := Function.Injective.countable (f := LabelList.entries)
    (by intro a b h; cases a; cases b; cases h; rfl)
  exact (Set.to_countable A).measurableSet

theorem measurable_pathOf (p : Parameters) (i : Row p) : Measurable (fun s => pathOf p s i) := by
  have h : Continuous (fun x : ConfigurationPath p.N => particle x i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ConfigurationPath p.N × Time => z.1 z.2 i)
    fun_prop
  exact h.measurable.comp measurable_snd.snd

theorem measurable_slot (p : Parameters) (i : Row p) :
    Measurable (fun s : SlabSample p => s.2.1.val i) :=
  (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd.fst)

theorem measurable_terminal (p : Parameters) (i : Row p) :
    Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
  have heval : Measurable (fun z : (Row p → R3) × Row p => z.1 z.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact heval.comp (measurable_fst.snd.prodMk (measurable_slot p i))

theorem measurableSet_eligible (p : Parameters) (i : Row p) :
    MeasurableSet {s : SlabSample p | eligible p s i} := by
  have h1 : MeasurableSet {s : SlabSample p |
      ∀ k, k ≠ i → closeScale p.spatial (D p) < dist (s.1.1 i) (s.1.1 k)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (by fun_prop)
  have h2 : MeasurableSet {s : SlabSample p |
      ∀ j, j ≠ s.2.1.val i → closeScale p.spatial (D p) <
        dist (s.1.2 (s.2.1.val i)) (s.1.2 j)} := by
    have he : {s : SlabSample p | ∀ j, j ≠ s.2.1.val i →
        closeScale p.spatial (D p) < dist (s.1.2 (s.2.1.val i)) (s.1.2 j)} =
        ⋂ j : Row p, {s | j = s.2.1.val i ∨ closeScale p.spatial (D p) <
          dist (s.1.2 (s.2.1.val i)) (s.1.2 j)} := by
      ext s
      simp only [mem_setOf_eq, mem_iInter, or_iff_not_imp_left]
    rw [he]
    exact MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun measurable_const (measurable_slot p i)).union
        (measurableSet_lt measurable_const
          ((measurable_terminal p i).dist ((measurable_pi_apply j).comp measurable_fst.snd)))
  have hm := (measurableSet_halfMinus p).preimage
    (((measurable_pi_apply i).comp measurable_fst.fst).prodMk (measurable_pathOf p i))
  have hp := (measurableSet_halfPlus p).preimage
    ((measurable_terminal p i).prodMk (measurable_pathOf p i))
  exact h1.inter (h2.inter (hm.inter hp))

theorem measurable_eligibility_indicator (p : Parameters) (i : Row p) :
    Measurable (fun s : SlabSample p => decide (eligible p s i)) := by
  classical
  have hm : Measurable (fun s : SlabSample p => if eligible p s i then true else false) :=
    Measurable.ite (measurableSet_eligible p i)
      (measurable_const (a := true)) (measurable_const (a := false))
  convert hm using 1
  funext s
  by_cases hs : eligible p s i <;> simp [hs]

theorem measurable_expose (p : Parameters) : Measurable (expose p) := by
  apply Measurable.prodMk measurable_fst.fst
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => (measurable_eligibility_indicator p i).comp measurable_fst
  · apply Measurable.prodMk measurable_snd
    apply Measurable.of_eval
    intro i
    apply Measurable.ite
      ((measurableSet_allocation p {L | i ∈ retained p L}).preimage measurable_snd)
      measurable_const
    exact measurable_inr.comp
      (((measurable_slot p i).comp measurable_fst).prodMk
        ((measurable_pathOf p i).comp measurable_fst))

theorem measurable_sourceKey (p : Parameters) (i : Row p) : Measurable (sourceKey p i) := by
  apply Measurable.prodMk (measurable_expose p)
  apply Measurable.prodMk measurable_fst.snd.fst
  apply Measurable.of_eval
  intro k
  by_cases hk : k = i
  · simpa only [hk, ite_true] using
      (measurable_const (a := ContinuousMap.const Time (0 : R3)) :
        Measurable (fun _ : Marked p => ContinuousMap.const Time (0 : R3)))
  · simpa only [if_neg hk, Function.comp_def] using (measurable_pathOf p k).comp measurable_fst

end SFLean.Full.W.LNX045
