module

public import SFLean.Full.Fix2.LTOR.MassNodes
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.F2LTO004
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem continuous_containerParticlePath (N : ℕ) (i : Fin N) :
    Continuous (fun ω : ContainerPath N => containerParticlePath N ω i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ContainerPath N × Time => z.1 z.2 i)
  fun_prop

theorem normalizedHalfBridge_probability (p : SlabParams) (x y : R3) :
    IsProbabilityMeasure (normalizedHalfBridge p x y) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise 1) := by
    unfold independentNoise
    infer_instance
  let : IsProbabilityMeasure
      (normalizedEuclideanBridge 1 p.t (fun _ => x) (fun _ => y)) := by
    unfold normalizedEuclideanBridge
    infer_instance
  unfold normalizedHalfBridge
  infer_instance

theorem measurable_nearestLift (p : SlabParams) :
    Measurable (fun z : R3 × Torus (side p) => nearestLift p z.1 z.2) := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  apply Measurable.add measurable_fst
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro c
  have hrep := measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco (side p).val (-((side p).val / 2))).measurable
  exact hrep.comp ((measurable_pi_apply c).comp measurable_snd |>.sub
    (AddCircle.measurable_mk'.comp ((by fun_prop : Continuous (fun x : R3 => x c)).measurable.comp
      measurable_fst)))

theorem measurable_anchor (p : SlabParams) (i : Row p) :
    Measurable (fun E : Exposed p => anchor p E i) := by
  let : Countable (LabelList p) := Function.Injective.countable (f := LabelList.entries)
    (by intro a b h; cases a; cases b; cases h; rfl)
  let f (L : Allocation p) : Cell p :=
    if h : ∃ v, i ∈ (L v).entries then h.choose else fun _ => ⟨0, p.K.property⟩
  exact (measurable_of_countable f).comp measurable_snd.snd.fst

theorem continuous_minusExtension (p : SlabParams) : Continuous (minusExtension p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project (side p) (z.1 (minusTime z.2)))
  unfold minusTime project
  fun_prop

theorem continuous_plusExtension (p : SlabParams) : Continuous (plusExtension p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project (side p) (z.1 (plusTime z.2)))
  unfold plusTime project
  fun_prop

theorem measurableSet_halfAvoid (p : SlabParams) (A : Set Time) (hA : IsClosed A) :
    MeasurableSet {z : RowPath p × RowPath p |
      ∀ s ∈ A, r p < torusDistance (side p) (z.1 s) (z.2 s)} := by
  have hc : Continuous (fun z : (RowPath p × RowPath p) × Time =>
      torusDistance (side p) (z.1.1 z.2) (z.1.2 z.2)) := by
    unfold torusDistance
    fun_prop
  have hclosed : IsClosed {z : (RowPath p × RowPath p) × Time |
      z.2 ∈ A ∧ torusDistance (side p) (z.1.1 z.2) (z.1.2 z.2) ≤ r p} :=
    (hA.preimage continuous_snd).inter (isClosed_le hc continuous_const)
  have hproj := isClosedMap_fst_of_compactSpace _ hclosed
  convert hproj.isOpen_compl.measurableSet using 1
  ext z
  simp

theorem measurableSet_frozenHalfAvoid (p : SlabParams) (A : Set Time) (hA : IsClosed A) :
    MeasurableSet {z : Exposed p × RowPath p |
      ∀ k j η, z.1.2.2.2 k = Sum.inr (j, η) →
        ∀ s ∈ A, r p < torusDistance (side p) (z.2 s) (η s)} := by
  let f : Unit ⊕ (Row p × RowPath p) → RowPath p :=
    Sum.elim (fun _ => ContinuousMap.const Time 0) Prod.snd
  have hf : Measurable f := measurable_const.sumElim measurable_snd
  have hleft : MeasurableSet (Sum.inl '' (univ : Set Unit) : Set (Unit ⊕ (Row p × RowPath p))) :=
    MeasurableSet.inl_image MeasurableSet.univ
  have hk (k : Row p) : MeasurableSet {z : Exposed p × RowPath p |
      ∀ j η, z.1.2.2.2 k = Sum.inr (j, η) →
        ∀ s ∈ A, r p < torusDistance (side p) (z.2 s) (η s)} := by
    have hm : Measurable (fun z : Exposed p × RowPath p => z.1.2.2.2 k) :=
      (measurable_pi_apply k).comp measurable_fst.snd.snd.snd
    have hh := (hleft.preimage hm).union ((measurableSet_halfAvoid p A hA).preimage
      (measurable_snd.prodMk (hf.comp hm)))
    convert hh using 1
    ext z
    cases h : z.1.2.2.2 k with
    | inl v => simp [f, h]
    | inr v => rcases v with ⟨j, η⟩; simp [f, h]
  simpa only [ofPred_forall] using MeasurableSet.iInter hk

theorem measurableSet_minusSuccess (hb : HalfEventsBorelStatement)
    (p : SlabParams) (hs : standing p) (i : Row p) :
    MeasurableSet {z : Exposed p × RowPath p | minusSuccess p z.1 i z.2} := by
  exact ((hb p hs).1.preimage
    (((measurable_pi_apply i).comp measurable_fst.fst.fst).prodMk measurable_snd)).inter
      (measurableSet_frozenHalfAvoid p {s | s.val ≤ 1/2}
        (isClosed_le continuous_subtype_val continuous_const))

theorem measurableSet_plusSuccess (hb : HalfEventsBorelStatement)
    (p : SlabParams) (hs : standing p) (j : Row p) :
    MeasurableSet {z : Exposed p × RowPath p | plusSuccess p z.1 j z.2} := by
  exact ((hb p hs).2.1.preimage
    (((measurable_pi_apply j).comp measurable_fst.fst.snd).prodMk measurable_snd)).inter
      (measurableSet_frozenHalfAvoid p {s | 1/2 ≤ s.val}
        (isClosed_le continuous_const continuous_subtype_val))

theorem measurable_joint_euclideanPaths (N : ℕ) (β : Duration) :
    Measurable (fun z : (Start N × Start N) × (Direction N → Noise) =>
      euclideanPaths N β z.1.1 z.1.2 z.2) := by
  let F (z : (Start N × Start N) × (Direction N → C(Time, ℝ))) : ContainerPath N :=
    ⟨fun t i => WithLp.toLp 2 (fun c => z.1.1 i c + t.val * (z.1.2 i c - z.1.1 i c) +
      Real.sqrt (2 * β.val) * z.2 (i, c) t), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ((Start N × Start N) × (Direction N → C(Time, ℝ))) × Time =>
      fun i => WithLp.toLp 2 (fun c => z.1.1.1 i c + z.2.val * (z.1.1.2 i c - z.1.1.1 i c) +
        Real.sqrt (2 * β.val) * z.1.2 (i, c) z.2))
    fun_prop
  have hm : Measurable (fun z : (Start N × Start N) × (Direction N → Noise) =>
      F (z.1, fun d => bridge (z.2 d))) := hF.measurable.comp (measurable_fst.prodMk
    (Measurable.of_eval fun d => measurable_bridge.comp ((measurable_pi_apply d).comp measurable_snd)))
  convert hm using 1
  funext z
  ext t i c
  rfl

theorem measurable_half_mass {α : Type*} [MeasurableSpace α] (p : SlabParams)
    (x y : α → R3) (hx : Measurable x) (hy : Measurable y)
    (S : Set (α × C(Time, R3))) (hS : MeasurableSet S) :
    Measurable (fun a => normalizedHalfBridge p (x a) (y a) {b | (a, b) ∈ S}) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise 1) := by unfold independentNoise; infer_instance
  let H (z : α × (Direction 1 → Noise)) : C(Time, R3) :=
    containerParticlePath 1 (euclideanPaths 1 p.t (fun _ => x z.1) (fun _ => y z.1) z.2) 0
  have hH : Measurable H := (continuous_containerParticlePath 1 0).measurable.comp
    ((measurable_joint_euclideanPaths 1 p.t).comp
      (((Measurable.of_eval fun _ => hx.comp measurable_fst).prodMk
        (Measurable.of_eval fun _ => hy.comp measurable_fst)).prodMk measurable_snd))
  have hm := measurable_measure_prodMk_left (ν := independentNoise 1)
    (hS.preimage (measurable_fst.prodMk hH))
  convert hm using 1
  funext a
  have hSa : MeasurableSet {b : C(Time, R3) | (a, b) ∈ S} := measurable_prodMk_left hS
  rw [normalizedHalfBridge, Measure.map_apply (continuous_containerParticlePath 1 0).measurable
    hSa]
  rw [normalizedEuclideanBridge, Measure.map_apply (measurable_euclideanPaths 1 p.t _ _)
    (hSa.preimage (continuous_containerParticlePath 1 0).measurable)]
  rfl

theorem HalfProbabilitiesBorelStatementV2_holds :
    SFLean.Full.Fix2.LTOR.HalfProbabilitiesBorelStatementV2 := by
  intro hb _ p hs i j
  have hstart : Measurable (fun E : Exposed p =>
      nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i)) :=
    (measurable_nearestLift p).comp
      (((measurable_of_countable (cellCenter p)).comp (measurable_anchor p i)).prodMk
        ((measurable_pi_apply i).comp measurable_fst.fst))
  have hend : Measurable (fun z : Exposed p × R3 => nearestLift p z.2 (z.1.1.2 j)) :=
    (measurable_nearestLift p).comp
      (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst.fst.snd))
  constructor
  · exact measurable_half_mass p _ _ (hstart.comp measurable_fst) measurable_snd _
      ((measurableSet_minusSuccess hb p hs i).preimage
        (measurable_fst.fst.prodMk ((continuous_minusExtension p).measurable.comp measurable_snd)))
  · have hm := measurable_half_mass p _ _ measurable_snd hend _
      ((measurableSet_plusSuccess hb p hs j).preimage
        (measurable_fst.fst.prodMk ((continuous_plusExtension p).measurable.comp measurable_snd)))
    exact hm.ite (measurableSet_le (hend.sub measurable_snd).norm measurable_const) measurable_const

theorem HalfProbabilitiesRangeStatementV2_holds :
    SFLean.Full.Fix2.LTOR.HalfProbabilitiesRangeStatementV2 := by
  intro p _ E i j u
  have hbound (x y : R3) (A : Set C(Time, R3)) : normalizedHalfBridge p x y A ≤ 1 := by
    let := normalizedHalfBridge_probability p x y
    exact prob_le_one
  constructor
  · exact hbound _ _ _
  · unfold pPlusV2
    split_ifs
    · exact hbound _ _ _
    · exact bot_le

end SFLean.Full.W.F2LTO004
