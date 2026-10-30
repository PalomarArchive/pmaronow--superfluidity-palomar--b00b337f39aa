module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section

/-!
# Factorization of disjoint interacting blocks

Source: Chapter 7, Lemma 7.8, Steps 3–4, and Lemma 7.9, part (3).
The outside paths remain fixed in the absorbed row measures throughout.
-/

noncomputable section

open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical

namespace SFLean.Surgery

variable {I J P : Type*} [DecidableEq I] [MeasurableSpace P]

/-- Integrating every coordinate read by a function makes its marginal constant. -/
theorem lmarginal_constant_of_depends_on {μ : I → Measure P} {S : Finset I}
    {f : (I → P) → ℝ≥0∞}
    (hf : ∀ x y : I → P, (∀ i ∈ S, x i = y i) → f x = f y)
    (x y : I → P) : lmarginal μ S f x = lmarginal μ S f y := by
  unfold lmarginal
  congr 1
  funext z
  apply hf
  intro i hi
  simp [updateFinset, hi]

/-- Measurable functions on disjoint coordinate blocks have product marginals. -/
theorem lmarginal_mul_disjoint_blocks (hB1 : NodeB1Statement I P)
    {μ : I → Measure P} [∀ i, SigmaFinite (μ i)] {S T : Finset I}
    (hST : Disjoint S T) {f g : (I → P) → ℝ≥0∞}
    (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ x y : I → P, (∀ i ∈ S, x i = y i) → f x = f y)
    (hg : ∀ x y : I → P, (∀ i ∈ T, x i = y i) → g x = g y)
    (ω : I → P) :
    lmarginal μ (S ∪ T) (fun z => f z * g z) ω =
      lmarginal μ S f ω * lmarginal μ T g ω := by
  have hfind : ∀ x y : I → P, (∀ i ∉ T, x i = y i) → f x = f y := by
    intro x y hxy
    apply hf x y
    intro i hi
    exact hxy i (fun hit => (Finset.disjoint_left.1 hST hi hit))
  have hinner : lmarginal μ T (fun z => f z * g z) =
      fun x => f x * lmarginal μ T g ω := by
    funext x
    rw [hB1.2.1 hfind hgm x, lmarginal_constant_of_depends_on hg x ω]
  rw [lmarginal_union μ (fun z => f z * g z) (hfm.mul hgm) hST, hinner]
  calc
    lmarginal μ S (fun x => f x * lmarginal μ T g ω) ω =
        lmarginal μ S (fun x => lmarginal μ T g ω * f x) ω := by
      congr 1
      funext x
      exact mul_comm _ _
    _ = lmarginal μ T g ω * lmarginal μ S f ω :=
      hB1.2.1 (fun _ _ _ => rfl) hfm ω
    _ = _ := mul_comm _ _

namespace Fiber

variable (F : Fiber I J P)

omit [DecidableEq I] in
/-- With no fixed opponents, the block event reads only its own coordinates. -/
theorem passBlock_empty_congr (W : Finset I) (x y : I → P)
    (hxy : ∀ i ∈ W, x i = y i) :
    x ∈ F.passBlock W ∅ ↔ y ∈ F.passBlock W ∅ := by
  simp only [passBlock, Set.mem_ofPred_eq, notMem_empty, IsEmpty.forall_iff,
    implies_true, and_true]
  constructor
  · intro h i hi k hk hki
    rw [← hxy i hi, ← hxy k hk]
    exact h i hi k hk hki
  · intro h i hi k hk hki
    rw [hxy i hi, hxy k hk]
    exact h i hi k hk hki

omit [DecidableEq I] in
/-- The block indicator is unchanged when its block coordinates agree. -/
theorem passBlock_empty_indicator_congr (W : Finset I) (x y : I → P)
    (hxy : ∀ i ∈ W, x i = y i) :
    (F.passBlock W ∅).indicator (1 : (I → P) → ℝ≥0∞) x =
      (F.passBlock W ∅).indicator 1 y := by
  have h := F.passBlock_empty_congr W x y hxy
  by_cases hx : x ∈ F.passBlock W ∅
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.1 hx)]
    rfl
  · rw [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (fun hy => hx (h.2 hy))]

omit [DecidableEq I] in
/-- Internal block checks define a measurable event. -/
theorem measurableSet_passBlock_empty (hF : FiberLaws F) (W : Finset I) :
    MeasurableSet (F.passBlock W ∅) := by
  have hset : F.passBlock W ∅ = ⋂ i ∈ W, ⋂ k ∈ W, ⋂ (_ : k ≠ i),
      (fun z : I → P => (z i, z k)) ⁻¹' F.ok i k := by
    ext z
    simp [passBlock]
  rw [hset]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
  refine MeasurableSet.biInter (Set.to_countable _) fun k _ => ?_
  refine MeasurableSet.iInter fun _ => ?_
  exact ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)

/-- Universal joining checks split the union's block event into two events. -/
theorem passBlock_empty_union (hF : FiberLaws F) (S T : Finset I)
    (hjoin : ∀ i ∈ S, ∀ k ∈ T, F.ok i k = Set.univ) :
    F.passBlock (S ∪ T) ∅ = F.passBlock S ∅ ∩ F.passBlock T ∅ := by
  ext z
  simp only [passBlock, Set.mem_ofPred_eq, Set.mem_inter_iff,
    notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · intro h
    exact ⟨fun i hi k hk hki => h i (mem_union_left T hi) k (mem_union_left T hk) hki,
      fun i hi k hk hki => h i (mem_union_right S hi) k (mem_union_right S hk) hki⟩
  · rintro ⟨hS, hT⟩ i hi k hk hki
    rcases mem_union.1 hi with hi | hi <;> rcases mem_union.1 hk with hk | hk
    · exact hS i hi k hk hki
    · rw [hjoin i hi k hk]
      exact Set.mem_univ _
    · apply (hF.2.2.2.2 k i (z k) (z i)).1
      rw [hjoin k hk i hi]
      exact Set.mem_univ _
    · exact hT i hi k hk hki

/-- The retained check indicator factors when no check joins the two blocks. -/
theorem passBlock_empty_indicator_union (hF : FiberLaws F) (S T : Finset I)
    (hjoin : ∀ i ∈ S, ∀ k ∈ T, F.ok i k = Set.univ) :
    (F.passBlock (S ∪ T) ∅).indicator (1 : (I → P) → ℝ≥0∞) =
      fun z => (F.passBlock S ∅).indicator 1 z * (F.passBlock T ∅).indicator 1 z := by
  rw [F.passBlock_empty_union hF S T hjoin]
  funext z
  by_cases hS : z ∈ F.passBlock S ∅ <;> by_cases hT : z ∈ F.passBlock T ∅ <;>
    simp [hS, hT]

/-- Disjoint interacting blocks factor against the same absorbed row measures. -/
theorem zBlock_union_factor (hB1 : NodeB1Statement I P) (hF : FiberLaws F)
    (τ : I ≃ J) (O S T : Finset I) (ω : I → P) (hST : Disjoint S T)
    (hjoin : ∀ i ∈ S, ∀ k ∈ T, F.ok i k = Set.univ) :
    F.ZBlock τ O (S ∪ T) ∅ ω = F.ZBlock τ O S ∅ ω * F.ZBlock τ O T ∅ ω := by
  have (i : I) : IsFiniteMeasure (F.K i (τ i)) := hF.1 i (τ i)
  have (i : I) : IsFiniteMeasure (F.absorbed τ O ω i) := by
    dsimp [absorbed]
    infer_instance
  unfold ZBlock
  rw [F.passBlock_empty_indicator_union hF S T hjoin]
  exact lmarginal_mul_disjoint_blocks hB1 hST
    (measurable_one.indicator (F.measurableSet_passBlock_empty hF S))
    (measurable_one.indicator (F.measurableSet_passBlock_empty hF T))
    (F.passBlock_empty_indicator_congr S) (F.passBlock_empty_indicator_congr T) ω

end Fiber

/-- The exact frozen B1Factor contract, with its B1 dependency explicit. -/
theorem node_b1_factor (F : Fiber I J P) : NodeB1FactorStatement F := by
  intro hB1 hF τ O S T ω _hO hST hjoin
  exact F.zBlock_union_factor hB1 hF τ O S T ω hST hjoin

end SFLean.Surgery
