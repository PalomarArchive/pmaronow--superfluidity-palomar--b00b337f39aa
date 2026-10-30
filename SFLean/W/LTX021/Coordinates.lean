module

public import SFLean.Full.Torus.Exposure
public import Mathlib.Data.Countable.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option maxHeartbeats 400000

namespace SFLean.Full.W.LTX021
open SFLean.Full.Torus SFLean.Full.Defs.Paths

theorem labelList_countable (p : SlabParams) : Countable (LabelList p) :=
  Function.Injective.countable (f := LabelList.entries) (by
    intro a b h
    cases a
    cases b
    cases h
    rfl)

theorem measurable_rows (p : SlabParams) : Measurable (rows p) := by
  letI := labelList_countable p
  exact (measurable_of_countable (retained p)).comp measurable_snd.snd.fst

theorem measurable_anchor (p : SlabParams) (i : Row p) :
    Measurable (fun E => anchor p E i) := by
  letI := labelList_countable p
  exact (measurable_of_countable (fun L : Allocation p =>
    if h : ∃ v, i ∈ (L v).entries then h.choose else fun _ => ⟨0,p.K.property⟩)).comp
      measurable_snd.snd.fst

theorem measurable_frozenPath (p : SlabParams) (i : Row p) :
    Measurable (fun E => frozenPath p E i) := by
  have h : (fun E => frozenPath p E i) = (fun E : Exposed p => Sum.elim
      (fun _ : Unit => (ContinuousMap.const Time 0 : RowPath p)) Prod.snd (E.2.2.2 i)) := by
    funext E
    unfold frozenPath
    cases E.2.2.2 i with
    | inl u => rfl
    | inr z => cases z; rfl
  rw [h]
  exact (measurable_const.sumElim measurable_snd).comp
    ((measurable_pi_apply i).comp measurable_snd.snd.snd)

theorem measurableSet_matchesFrozen (p : SlabParams) (π : Equiv.Perm (Row p)) :
    MeasurableSet {E | matchesFrozen p E π} := by
  have hi (i : Row p) : MeasurableSet {E : Exposed p |
      ∀ j ω, E.2.2.2 i = Sum.inr (j,ω) → π i = j} := by
    have hs : MeasurableSet {s : Unit ⊕ (Row p × RowPath p) |
        ∀ j ω, s = Sum.inr (j,ω) → π i = j} := by
      apply measurableSet_sum_iff.mpr
      constructor
      · simp
      · convert measurableSet_eq_fun measurable_const
          (measurable_fst : Measurable (Prod.fst : Row p × RowPath p → Row p)) using 1
        ext z
        simp only [mem_preimage, mem_setOf_eq, Sum.inr.injEq]
        constructor
        · intro h
          exact h z.1 z.2 rfl
        · intro h j ω hz
          exact h.trans (congrArg Prod.fst hz)
    exact hs.preimage ((measurable_pi_apply i).comp measurable_snd.snd.snd)
  simpa only [matchesFrozen, Set.setOf_forall] using MeasurableSet.iInter hi

theorem continuous_torusDistance (L : Length) :
    Continuous (fun z : Torus L × Torus L => torusDistance L z.1 z.2) := by
  unfold torusDistance
  fun_prop

theorem continuous_joinRows (p : SlabParams) : Continuous (joinRows p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (Row p → RowPath p) × Time => fun i => z.1 i z.2)
  fun_prop

attribute [local irreducible] anchor rows cellDist torusDistance

theorem measurableSet_avoidance (p : SlabParams) :
    MeasurableSet {z : RowPath p × RowPath p |
      ∀ t : Time, r p < torusDistance (side p) (z.1 t) (z.2 t)} := by
  have he : Continuous (fun z : Time × (RowPath p × RowPath p) =>
      (z.2.1 z.1, z.2.2 z.1)) := by fun_prop
  have hc : IsClosed {z : Time × (RowPath p × RowPath p) |
      torusDistance (side p) (z.2.1 z.1) (z.2.2 z.1) ≤ r p} :=
    isClosed_le ((continuous_torusDistance (side p)).comp he) continuous_const
  have hproj : IsClosed {z : RowPath p × RowPath p |
      ∃ t : Time, torusDistance (side p) (z.1 t) (z.2 t) ≤ r p} := by
    convert (isClosedMap_snd_of_compactSpace (X := Time)
      (Y := RowPath p × RowPath p) _ hc) using 1
    ext z
    simp
  exact (show IsOpen {z : RowPath p × RowPath p | ∀ t : Time,
    r p < torusDistance (side p) (z.1 t) (z.2 t)} from by
      simpa only [Set.compl_setOf, not_exists, not_le] using hproj.isOpen_compl).measurableSet

theorem measurableSet_pairCheck (p : SlabParams) :
    MeasurableSet {z : Exposed p × (Row p → RowPath p) | pairCheck p z.1 z.2} := by
  have hm (i : Row p) : MeasurableSet {z : Exposed p × (Row p → RowPath p) |
      i ∈ rows p z.1} :=
    ((Set.to_countable {R : Finset (Row p) | i ∈ R}).measurableSet).preimage
      ((measurable_rows p).comp measurable_fst)
  have hp (i k : Row p) : MeasurableSet {z : Exposed p × (Row p → RowPath p) |
      pass p z.1 i k (z.2 i) (z.2 k)} := by
    change MeasurableSet {z : Exposed p × (Row p → RowPath p) |
      cellDist p (anchor p z.1 i) (anchor p z.1 k) ≤ 123 →
        ∀ t, r p < torusDistance (side p) (z.2 i t) (z.2 k t)}
    have hn : MeasurableSet {z : Exposed p × (Row p → RowPath p) |
        cellDist p (anchor p z.1 i) (anchor p z.1 k) ≤ 123} := by
      exact ((Set.to_countable {v : Cell p × Cell p | cellDist p v.1 v.2 ≤ 123}).measurableSet).preimage
        (((measurable_anchor p i).comp measurable_fst).prodMk
          ((measurable_anchor p k).comp measurable_fst))
    have ha : Measurable (fun z : Exposed p × (Row p → RowPath p) => (z.2 i,z.2 k)) :=
      ((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
    exact hn.imp ((measurableSet_avoidance p).preimage ha)
  simp only [pairCheck, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply (hm i).imp
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro k
  apply (hm k).imp
  by_cases hik : i < k
  · simpa only [hik, true_implies] using hp i k
  · simp [hik]

theorem measurable_reconstruct (p : SlabParams) (π : Equiv.Perm (Row p)) :
    Measurable (fun z : Exposed p × (Row p → RowPath p) => reconstruct p z.1 π z.2) := by
  exact (measurable_fst.fst.prodMk
    (measurable_const.prodMk ((continuous_joinRows p).measurable.comp measurable_snd))).prodMk
      measurable_fst.snd.snd.fst

theorem measurable_representative (N : ℕ) (L : Length) : Measurable (representative N L) := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  apply Measurable.of_eval
  intro i
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro c
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco L.val 0).measurable.comp
      ((measurable_pi_apply c).comp (measurable_pi_apply i)))

end SFLean.Full.W.LTX021
