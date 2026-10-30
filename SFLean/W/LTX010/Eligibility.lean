module

public import SFLean.W.LTX010.LiftBorel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.LTX010
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem isCompact_meshWindow (p : SlabParams) (k : ℕ) :
    IsCompact (meshWindow p k) := by
  apply IsClosed.isCompact
  exact (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)

theorem isCompact_firstWindow (p : SlabParams) : IsCompact (firstWindow p) :=
  (isClosed_le continuous_subtype_val continuous_const).isCompact

theorem isCompact_lastWindow (p : SlabParams) : IsCompact (lastWindow p) :=
  (isClosed_le continuous_const continuous_subtype_val).isCompact

theorem measurable_oscillation (p : SlabParams) (k : ℕ) :
    Measurable (fun x : RowPath p => oscillation p x k) :=
  (measurable_diameterOn p (meshWindow p k) (isCompact_meshWindow p k)).div_const _

theorem measurable_meshAverage (p : SlabParams) (I : Finset ℕ) (d : ℝ) :
    Measurable (fun x : RowPath p => (∑ k ∈ I, (1 + oscillation p x k)^3) / d) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro k _
  exact (measurable_const.add (measurable_oscillation p k)).pow_const 3

theorem measurableSet_meshMaximum (p : SlabParams) (I : Finset ℕ) :
    MeasurableSet {x : RowPath p | ∀ k ∈ I, oscillation p x k ≤ D p ^ (1/12 : ℝ)} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_oscillation p k) measurable_const

theorem measurableSet_halfMinus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfMinus p z.1 z.2} := by
  have he : MeasurableSet {z : Torus (side p) × RowPath p |
      z.2 zeroTime = z.1} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd)
      measurable_fst
  have hs : Measurable (fun z : Torus (side p) × RowPath p => z.2) := measurable_snd
  have hb := (measurableSet_liftBound p {s : Time | s.val ≤ 1/2} zeroTime 20).preimage
    hs
  have hm := (measurableSet_meshMaximum p (Finset.range (mt p))).preimage
    hs
  have ha := (measurableSet_le
    (measurable_meshAverage p (Finset.range (mt p)) (mt p))
      (measurable_const (a := 2*p.sc.Creg))).preimage
    hs
  have hw := (measurableSet_le
    (measurable_diameterOn p (firstWindow p) (isCompact_firstWindow p))
      (measurable_const (a := s0 p/8))).preimage hs
  exact he.inter (hb.inter (hm.inter (ha.inter hw)))

theorem measurableSet_halfPlus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfPlus p z.1 z.2} := by
  have he : MeasurableSet {z : Torus (side p) × RowPath p |
      z.2 oneTime = z.1} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval oneTime).comp measurable_snd)
      measurable_fst
  have hs : Measurable (fun z : Torus (side p) × RowPath p => z.2) := measurable_snd
  have hb := (measurableSet_liftBound p {s : Time | 1/2 ≤ s.val} oneTime 20).preimage
    hs
  have hm := (measurableSet_meshMaximum p (Finset.Ico (mt p) (2*mt p))).preimage
    hs
  have ha := (measurableSet_le
    (measurable_meshAverage p (Finset.Ico (mt p) (2*mt p)) (mt p))
      (measurable_const (a := 2*p.sc.Creg))).preimage hs
  have hw := (measurableSet_le
    (measurable_diameterOn p (lastWindow p) (isCompact_lastWindow p))
      (measurable_const (a := s0 p/8))).preimage hs
  exact he.inter (hb.inter (hm.inter (ha.inter hw)))

theorem measurable_pathOf (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => pathOf p s i) := by
  have hc : Continuous (fun x : ConfigurationPath p.N (side p) =>
      particlePath p.N (side p) x i) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ConfigurationPath p.N (side p) × Time => z.1 z.2 i)
    fun_prop
  exact hc.measurable.comp measurable_snd.snd

theorem measurable_slot (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.2.1.val i) :=
  (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd.fst)

theorem measurable_terminalCut (p : SlabParams) (i : Row p) :
    Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
  have he : Measurable (fun z : (Row p → Torus (side p)) × Row p => z.1 z.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact he.comp (measurable_fst.snd.prodMk (measurable_slot p i))

theorem continuous_torusDistance (L : Length) :
    Continuous (fun z : Torus L × Torus L => torusDistance L z.1 z.2) := by
  unfold torusDistance
  fun_prop

theorem measurableSet_eligible (p : SlabParams) (i : Row p) :
    MeasurableSet {s : SlabSample p | eligible p s i} := by
  have hi : Measurable (fun s : SlabSample p => s.1.1 i) := measurable_fst.fst.eval
  have ht := measurable_terminalCut p i
  have hstart : MeasurableSet {s : SlabSample p |
      ∀ k, k ≠ i → s0 p < torusDistance (side p) (s.1.1 i) (s.1.1 k)} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro _
    have hk : Measurable (fun s : SlabSample p => s.1.1 k) := measurable_fst.fst.eval
    apply measurableSet_lt measurable_const
    unfold torusDistance
    fun_prop
  have hend : MeasurableSet {s : SlabSample p | ∀ l, l ≠ s.2.1.val i →
      s0 p < torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro l
    have hl : Measurable (fun s : SlabSample p => s.1.2 l) := measurable_fst.snd.eval
    apply (measurableSet_eq_fun measurable_const (measurable_slot p i)).compl.imp
    apply measurableSet_lt measurable_const
    unfold torusDistance
    fun_prop
  have hm := (measurableSet_halfMinus p).preimage (hi.prodMk (measurable_pathOf p i))
  have hp := (measurableSet_halfPlus p).preimage (ht.prodMk (measurable_pathOf p i))
  exact hstart.inter (hend.inter (hm.inter hp))

theorem EligibilityBorelStatement_holds : SFLean.Full.Torus.EligibilityBorelStatement := by
  intro p _ i
  exact measurableSet_eligible p i

end SFLean.Full.W.LTX010
