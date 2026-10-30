module

public import SFLean.W.LTX063.AllocationMeasurable
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LTX063
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem labelList_countable (p : SlabParams) : Countable (LabelList p) :=
  Function.Injective.countable (f := LabelList.entries)
    (by intro a b h; cases a; cases b; cases h; rfl)

theorem anchor_measurable (p : SlabParams) (i : Row p) : Measurable (fun E => anchor p E i) := by
  letI := labelList_countable p
  have hm := measurable_of_countable (fun L : Allocation p =>
    anchor p (0, (fun _ => false, (L, fun _ => Sum.inl ()))) i)
  exact hm.comp measurable_snd.snd.fst

theorem nearestLift_measurable (p : SlabParams) :
    Measurable (fun z : R3 × Torus (side p) => nearestLift p z.1 z.2) := by
  unfold nearestLift
  apply measurable_fst.add
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  apply Measurable.of_eval
  intro c
  exact (intervalRepresentative_measurable (side p) (-((side p).val/2))).comp
    (by fun_prop)

theorem alltime_gt_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (A : Set Time) (hA : IsClosed A) (f : X × Time → ℝ)
    (hf : Continuous f) (r : ℝ) :
    MeasurableSet {x | ∀ t ∈ A, r < f (x, t)} := by
  let D : Set (X × Time) := {z | z.2 ∈ A ∧ f z ≤ r}
  have hD : IsClosed D := (hA.preimage continuous_snd).inter (isClosed_le hf continuous_const)
  have hproj : IsClosed (Prod.fst '' D) := isClosedMap_fst_of_compactSpace D hD
  have he : {x | ∀ t ∈ A, r < f (x, t)} = (Prod.fst '' D)ᶜ := by
    ext x
    constructor
    · intro hx
      rintro ⟨⟨y, t⟩, ht, hxy⟩
      change y = x at hxy
      subst y
      exact (not_lt_of_ge ht.2) (hx t ht.1)
    · intro hx t ht
      by_contra hn
      exact hx ⟨(x, t), ⟨ht, le_of_not_gt hn⟩, rfl⟩
  rw [he]
  exact hproj.isOpen_compl.measurableSet

theorem frozenPath_measurable (p : SlabParams) (k : Row p) :
    Measurable (fun E => frozenPath p E k) := by
  have hm : Measurable (fun E : Exposed p => E.2.2.2 k) :=
    (measurable_pi_apply k).comp measurable_snd.snd.snd
  have hs : Measurable (fun x : Unit ⊕ (Row p × RowPath p) =>
      Sum.elim (fun _ => ContinuousMap.const Time 0) Prod.snd x) :=
    measurable_const.sumElim measurable_snd
  convert hs.comp hm using 1
  funext E
  cases h : E.2.2.2 k <;> simp [frozenPath, Function.comp_def, h]

theorem pathPair_avoid_measurable (p : SlabParams) (A : Set Time) (hA : IsClosed A) :
    MeasurableSet {z : RowPath p × RowPath p |
      ∀ s ∈ A, r p < torusDistance (side p) (z.1 s) (z.2 s)} := by
  have hd : Continuous (fun z : (RowPath p × RowPath p) × Time =>
      torusDistance (side p) (z.1.1 z.2) (z.1.2 z.2)) := by
    unfold torusDistance
    fun_prop
  exact alltime_gt_measurable A hA _ hd (r p)

theorem obstacle_half_set_eq (p : SlabParams) (A : Set Time) :
    {z : Exposed p × RowPath p |
      ∀ k j η, z.1.2.2.2 k = Sum.inr (j, η) →
        ∀ s ∈ A, r p < torusDistance (side p) (z.2 s) (η s)} =
      ⋂ k, ({z | z.1.2.2.2 k = Sum.inl ()} ∪
        {z | ∀ s ∈ A, r p < torusDistance (side p) (z.2 s) (frozenPath p z.1 k s)}) := by
  ext z
  simp only [mem_setOf_eq, mem_iInter, mem_union]
  constructor
  · intro hz k
    cases hk : z.1.2.2.2 k with
    | inl u => left; cases u; rfl
    | inr x =>
        right
        simpa only [frozenPath, hk] using hz k x.1 x.2 hk
  · intro hz k j η hk
    have hh := (hz k).resolve_left (by simp [hk])
    simpa only [frozenPath, hk] using hh

theorem inlUnit_measurableSet (B : Type*) [MeasurableSpace B] :
    MeasurableSet ({Sum.inl ()} : Set (Unit ⊕ B)) := by
  apply measurableSet_sum_iff.mpr
  constructor
  · have he : Sum.inl ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ B)) =
        (univ : Set Unit) := by ext u; cases u; simp
    rw [he]
    exact MeasurableSet.univ
  · have he : Sum.inr ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ B)) =
        (∅ : Set B) := by ext x; simp
    rw [he]
    exact MeasurableSet.empty

theorem frozenLeft_measurable (p : SlabParams) (k : Row p) :
    MeasurableSet {z : Exposed p × RowPath p | z.1.2.2.2 k = Sum.inl ()} := by
  have hc : Measurable (fun z : Exposed p × RowPath p => z.1.2.2.2 k) :=
    (measurable_pi_apply k).comp measurable_fst.snd.snd.snd
  exact (inlUnit_measurableSet (Row p × RowPath p)).preimage hc

theorem frozenAvoid_measurable (p : SlabParams) (A : Set Time) (hA : IsClosed A)
    (k : Row p) : MeasurableSet {z : Exposed p × RowPath p |
      ∀ s ∈ A, r p < torusDistance (side p) (z.2 s) (frozenPath p z.1 k s)} := by
  have hp : Measurable (fun z : Exposed p × RowPath p => (z.2, frozenPath p z.1 k)) :=
    measurable_snd.prodMk ((frozenPath_measurable p k).comp measurable_fst)
  convert (pathPair_avoid_measurable p A hA).preimage hp using 1
  ext z
  rfl

theorem obstacle_half_measurable (p : SlabParams) (A : Set Time) (hA : IsClosed A) :
    MeasurableSet {z : Exposed p × RowPath p |
      ∀ k j η, z.1.2.2.2 k = Sum.inr (j, η) →
        ∀ s ∈ A, r p < torusDistance (side p) (z.2 s) (η s)} := by
  rw [obstacle_half_set_eq]
  exact MeasurableSet.iInter (fun k =>
    (frozenLeft_measurable p k).union (frozenAvoid_measurable p A hA k))

theorem minusExtension_continuous (p : SlabParams) : Continuous (minusExtension p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project (side p) (z.1 (minusTime z.2)))
  unfold minusTime project
  fun_prop

theorem plusExtension_continuous (p : SlabParams) : Continuous (plusExtension p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project (side p) (z.1 (plusTime z.2)))
  unfold plusTime project
  fun_prop

theorem minusSuccess_measurable (p : SlabParams) (i : Row p) :
    MeasurableSet {z : Exposed p × C(Time, R3) | minusSuccess p z.1 i (minusExtension p z.2)} := by
  have hm : Measurable (fun z : Exposed p × C(Time, R3) =>
      (z.1.1.1 i, minusExtension p z.2)) :=
    ((measurable_pi_apply i).comp measurable_fst.fst.fst).prodMk
      ((minusExtension_continuous p).measurable.comp measurable_snd)
  have hb := (halfMinus_measurable p).preimage hm
  have hmap : Measurable (fun z : Exposed p × C(Time, R3) => (z.1, minusExtension p z.2)) :=
    measurable_fst.prodMk ((minusExtension_continuous p).measurable.comp measurable_snd)
  have ho := (obstacle_half_measurable p {s | s.val ≤ 1/2}
    (isClosed_le (by fun_prop) continuous_const)).preimage
    hmap
  exact hb.inter ho

theorem plusSuccess_measurable (p : SlabParams) (j : Row p) :
    MeasurableSet {z : Exposed p × C(Time, R3) | plusSuccess p z.1 j (plusExtension p z.2)} := by
  have hm : Measurable (fun z : Exposed p × C(Time, R3) =>
      (z.1.1.2 j, plusExtension p z.2)) :=
    ((measurable_pi_apply j).comp measurable_fst.fst.snd).prodMk
      ((plusExtension_continuous p).measurable.comp measurable_snd)
  have hb := (halfPlus_measurable p).preimage hm
  have hmap : Measurable (fun z : Exposed p × C(Time, R3) => (z.1, plusExtension p z.2)) :=
    measurable_fst.prodMk ((plusExtension_continuous p).measurable.comp measurable_snd)
  have ho := (obstacle_half_measurable p {s | 1/2 ≤ s.val}
    (isClosed_le continuous_const (by fun_prop))).preimage
    hmap
  exact hb.inter ho

theorem normalizedEuclideanBridge_measurable (N : ℕ) (β : Duration) :
    Measurable (fun z : Start N × Start N => normalizedEuclideanBridge N β z.1 z.2) := by
  let F : (Start N × Start N) × (Direction N → Noise) → ContainerPath N :=
    fun z => euclideanPaths N β z.1.1 z.1.2 z.2
  have hF : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    apply Measurable.of_eval
    intro i
    apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
    apply Measurable.of_eval
    intro c
    change Measurable (fun z : (Start N × Start N) × (Direction N → Noise) =>
      z.1.1 i c + t.val * (z.1.2 i c - z.1.1 i c) +
        Real.sqrt (2*β.val) * bridge (z.2 (i, c)) t)
    have hb : Measurable (fun z : (Start N × Start N) × (Direction N → Noise) =>
        bridge (z.2 (i, c)) t) := (ContinuousMap.measurable_eval t).comp
      (measurable_bridge.comp ((measurable_pi_apply (i, c)).comp measurable_snd))
    exact (by fun_prop : Measurable (fun z : (Start N × Start N) × (Direction N → Noise) =>
      z.1.1 i c + t.val * (z.1.2 i c - z.1.1 i c))).add (hb.const_mul _)
  letI : IsProbabilityMeasure (independentNoise N) := by
    unfold independentNoise noiseLaw
    infer_instance
  have hm := (Measure.measurable_map F hF).comp
    (Measurable.map_prodMk_left (ν := independentNoise N) (α := Start N × Start N))
  simpa only [Measure.map_map hF measurable_prodMk_left, Function.comp_def, F,
    normalizedEuclideanBridge] using hm

theorem normalizedHalfBridge_measurable (p : SlabParams) :
    Measurable (fun z : R3 × R3 => normalizedHalfBridge p z.1 z.2) := by
  have hf : Measurable (fun x : ContainerPath 1 => containerParticlePath 1 x 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ContainerPath 1 × Time => z.1 z.2 0)
    fun_prop
  have he : Measurable (fun z : R3 × R3 =>
      ((fun _ : Fin 1 => z.1), (fun _ : Fin 1 => z.2))) := by fun_prop
  exact (Measure.measurable_map _ hf).comp
    ((normalizedEuclideanBridge_measurable 1 p.t).comp he)

theorem normalizedHalfBridge_probability (p : SlabParams) (x y : R3) :
    IsProbabilityMeasure (normalizedHalfBridge p x y) := by
  unfold normalizedHalfBridge normalizedEuclideanBridge independentNoise noiseLaw
  infer_instance

theorem parameter_event_measurable {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (ν : X → Measure Y) (hν : Measurable ν)
    (hprob : ∀ x, IsProbabilityMeasure (ν x)) (f : X → Z) (hf : Measurable f)
    (E : Set (Z × Y)) (hE : MeasurableSet E) :
    Measurable (fun x => ν x {y | (f x, y) ∈ E}) := by
  let κ : ProbabilityTheory.Kernel X Y := ⟨ν, hν⟩
  letI : ProbabilityTheory.IsMarkovKernel κ := ⟨hprob⟩
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ)
    (hE.preimage ((hf.comp measurable_fst).prodMk measurable_snd))

theorem pMinus_measurable (p : SlabParams) (i : Row p) :
    Measurable (fun z : Exposed p × R3 => pMinus p z.1 i z.2) := by
  have hx : Measurable (fun z : Exposed p × R3 =>
      nearestLift p (cellCenter p (anchor p z.1 i)) (z.1.1.1 i)) :=
    (nearestLift_measurable p).comp
      (((measurable_of_countable (cellCenter p)).comp
        ((anchor_measurable p i).comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_fst.fst.fst))
  apply parameter_event_measurable _
    ((normalizedHalfBridge_measurable p).comp (hx.prodMk measurable_snd))
    (fun _ => normalizedHalfBridge_probability p _ _) Prod.fst measurable_fst
    _ (minusSuccess_measurable p i)

theorem pPlus_measurable (p : SlabParams) (j : Row p) :
    Measurable (fun z : Exposed p × R3 => pPlus p z.1 j z.2) := by
  have hy : Measurable (fun z : Exposed p × R3 => nearestLift p z.2 (z.1.1.2 j)) :=
    (nearestLift_measurable p).comp (measurable_snd.prodMk
      ((measurable_pi_apply j).comp measurable_fst.fst.snd))
  have hm : Measurable (fun z : Exposed p × R3 =>
      (normalizedHalfBridge p z.2 (nearestLift p z.2 (z.1.1.2 j)))
        {b | plusSuccess p z.1 j (plusExtension p b)}) :=
    parameter_event_measurable _
      ((normalizedHalfBridge_measurable p).comp (measurable_snd.prodMk hy))
      (fun _ => normalizedHalfBridge_probability p _ _) Prod.fst measurable_fst
      _ (plusSuccess_measurable p j)
  exact hm.ite (measurableSet_le (hy.sub measurable_snd).norm measurable_const) measurable_const

end SFLean.Full.W.LTX063
