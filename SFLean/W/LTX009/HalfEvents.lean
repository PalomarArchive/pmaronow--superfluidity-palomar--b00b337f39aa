module

public import SFLean.W.LTX009.Lifted
public import SFLean.Full.Torus.Exposure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.LTX009
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem measurable_meshAverage (p : SlabParams) (F : Finset ℕ) :
    Measurable (fun x : RowPath p =>
      (∑ k ∈ F, (1 + oscillation p x k)^3) / (mt p : ℝ)) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro k _
  exact (measurable_const.add (measurable_oscillation p k)).pow_const 3

theorem measurableSet_halfTest (p : SlabParams) (a : Time) (A B : Set Time)
    (F : Finset ℕ) (hB : IsCompact B) :
    MeasurableSet {z : Torus (side p) × RowPath p |
      z.2 a = z.1 ∧
      (∀ s ∈ A, ‖lift p z.2 s - lift p z.2 a‖ ≤ 20) ∧
      (∀ k ∈ F, oscillation p z.2 k ≤ D p ^ (1/12 : ℝ)) ∧
      (∑ k ∈ F, (1 + oscillation p z.2 k)^3) / mt p ≤ 2*p.sc.Creg ∧
      diameterOn p z.2 B ≤ s0 p/8} := by
  have he : MeasurableSet {z : Torus (side p) × RowPath p | z.2 a = z.1} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval a).comp measurable_snd) measurable_fst
  have hm : MeasurableSet {x : RowPath p |
      ∀ k ∈ F, oscillation p x k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_oscillation p k) measurable_const
  exact he.inter (((measurableSet_liftBound (side p) A a 20).preimage measurable_snd).inter
    ((hm.preimage measurable_snd).inter
      (((measurableSet_le (measurable_meshAverage p F) measurable_const).preimage measurable_snd).inter
        ((measurableSet_le (measurable_diameterOn p B hB) measurable_const).preimage measurable_snd))))

theorem measurableSet_halfMinus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfMinus p z.1 z.2} := by
  exact measurableSet_halfTest p zeroTime {s : Time | s.val ≤ 1/2} (firstWindow p)
    (Finset.range (mt p)) (isCompact_firstWindow p)

theorem measurableSet_halfPlus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfPlus p z.1 z.2} := by
  exact measurableSet_halfTest p oneTime {s : Time | 1/2 ≤ s.val} (lastWindow p)
    (Finset.Ico (mt p) (2*mt p)) (isCompact_lastWindow p)

def distancePath (p : SlabParams) (z : RowPath p × RowPath p) : C(Time, ℝ) :=
  ⟨fun s => torusDistance (side p) (z.1 s) (z.2 s), by unfold torusDistance; fun_prop⟩

theorem continuous_distancePath (p : SlabParams) : Continuous (distancePath p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (RowPath p × RowPath p) × Time =>
    torusDistance (side p) (z.1.1 z.2) (z.1.2 z.2))
  unfold torusDistance
  fun_prop

theorem measurableSet_pairAvoid (p : SlabParams) :
    MeasurableSet {z : RowPath p × RowPath p |
      ∀ s : Time, r p < torusDistance (side p) (z.1 s) (z.2 s)} := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo
    (X := Time) isCompact_univ (isOpen_Ioi (a := r p))).preimage (continuous_distancePath p)
  simpa only [preimage_ofPred_eq, mapsTo_univ_iff, distancePath, ContinuousMap.coe_mk,
    mem_Ioi] using h.measurableSet

theorem measurable_frozenPath (p : SlabParams) (k : Row p) :
    Measurable (fun E : Exposed p => frozenPath p E k) := by
  have hm : Measurable (Sum.elim (fun _ : Unit => ContinuousMap.const Time (0 : Torus (side p)))
      (fun a : Row p × RowPath p => a.2)) := measurable_const.sumElim measurable_snd
  have hE : Measurable (fun E : Exposed p => E.2.2.2 k) := by fun_prop
  convert hm.comp hE using 1
  funext E
  cases he : E.2.2.2 k with
  | inl a => simp [frozenPath, he]
  | inr a => cases a; simp [frozenPath, he]

theorem measurable_frozenIsLeft (p : SlabParams) (k : Row p) :
    Measurable (fun E : Exposed p => (E.2.2.2 k).isLeft) := by
  have hm : Measurable (fun e : Unit ⊕ (Row p × RowPath p) => e.isLeft) :=
    measurable_const.sumElim measurable_const
  have hE : Measurable (fun E : Exposed p => E.2.2.2 k) := by fun_prop
  exact hm.comp hE

theorem avoidsFrozen_iff (p : SlabParams) (E : Exposed p) (x : RowPath p) :
    avoidsFrozen p E x ↔ ∀ k, (E.2.2.2 k).isLeft = true ∨
      ∀ s : Time, r p < torusDistance (side p) (x s) (frozenPath p E k s) := by
  unfold avoidsFrozen
  apply forall_congr'
  intro k
  cases he : E.2.2.2 k with
  | inl a => simp
  | inr a =>
    rcases a with ⟨j, y⟩
    simp [he, frozenPath]

theorem measurableSet_avoidsFrozen (p : SlabParams) :
    MeasurableSet {z : Exposed p × RowPath p | avoidsFrozen p z.1 z.2} := by
  have he : {z : Exposed p × RowPath p | avoidsFrozen p z.1 z.2} =
      ⋂ k, {z : Exposed p × RowPath p | (z.1.2.2.2 k).isLeft = true ∨
        ∀ s : Time, r p < torusDistance (side p) (z.2 s) (frozenPath p z.1 k s)} := by
    ext z
    simpa only [mem_iInter, mem_ofPred_eq] using avoidsFrozen_iff p z.1 z.2
  rw [he]
  apply MeasurableSet.iInter
  intro k
  have hflag : MeasurableSet {z : Exposed p × RowPath p | (z.1.2.2.2 k).isLeft = true} :=
    measurableSet_eq_fun ((measurable_frozenIsLeft p k).comp measurable_fst) measurable_const
  have hpair : Measurable (fun z : Exposed p × RowPath p => (z.2, frozenPath p z.1 k)) :=
    measurable_snd.prodMk ((measurable_frozenPath p k).comp measurable_fst)
  have ha := (measurableSet_pairAvoid p).preimage hpair
  exact hflag.union ha

theorem measurableSet_permitted (p : SlabParams) (i j : Row p) :
    MeasurableSet {z : Exposed p × RowPath p | z.2 ∈ permitted p z.1 i j} := by
  have hm : Measurable (fun z : Exposed p × RowPath p => (z.1.1.1 i, z.2)) := by fun_prop
  have hp : Measurable (fun z : Exposed p × RowPath p => (z.1.1.2 j, z.2)) := by fun_prop
  have hminus := (measurableSet_halfMinus p).preimage hm
  have hplus := (measurableSet_halfPlus p).preimage hp
  exact hminus.inter (hplus.inter (measurableSet_avoidsFrozen p))

theorem HalfEventsBorelStatement_holds : SFLean.Full.Torus.HalfEventsBorelStatement := by
  intro p _
  exact ⟨measurableSet_halfMinus p, measurableSet_halfPlus p, measurableSet_permitted p⟩

end SFLean.Full.W.LTX009
