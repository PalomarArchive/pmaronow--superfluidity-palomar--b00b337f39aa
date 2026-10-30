module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Equation (7.3): the general measurable split, ported from Probe 3. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J P : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace P]
namespace Fiber
variable (F : Fiber I J P) (hF : FiberLaws F) (hB1 : NodeB1Statement I P)
include hF

theorem measurableSet_passSet (S : Finset I) : MeasurableSet (F.passSet S) := by
  have : F.passSet S = ⋂ i ∈ S, ⋂ k, ⋂ (_ : k ≠ i),
      (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k := by
    ext ω; simp [passSet]
  rw [this]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)

theorem measurable_Φ (S : Finset I) : Measurable (F.Φ S) :=
  measurable_one.indicator (measurableSet_passSet F hF S)

theorem measurable_ZS (τ : I ≃ J) (S : Finset I) : Measurable (F.ZS τ S) := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  exact (measurable_Φ F hF S).lmarginal _


theorem measurable_Φin (T : Finset I) : Measurable (F.Φin T) := by
  have : F.passIn T = ⋂ i ∈ T, ⋂ k ∈ T, ⋂ (_ : k ≠ i),
      (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k := by
    ext ω; simp [passIn]
  refine measurable_one.indicator ?_
  rw [this]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
  refine MeasurableSet.biInter (Set.to_countable _) fun k _ => ?_
  refine MeasurableSet.iInter fun _ => ?_
  exact ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)

/-- (7.3): `∏_{all pairs} h = ∏_{pairs ⊂ Sᶜ} h · ∏_{pairs meeting S} h`. -/
theorem Φ_univ_split (S : Finset I) (ω : I → P) :
    F.Φ univ ω = F.Φin Sᶜ ω * F.Φ S ω := by
  have hset : F.passSet univ = F.passIn Sᶜ ∩ F.passSet S := by
    ext ω
    simp only [passSet, passIn, Set.mem_setOf_eq, Set.mem_inter_iff, mem_univ, true_implies,
      mem_compl]
    constructor
    · intro h
      exact ⟨fun i _ k _ hki => h i k hki, fun i _ k hki => h i k hki⟩
    · rintro ⟨hin, hS⟩ i k hki
      by_cases hi : i ∈ S
      · exact hS i hi k hki
      · by_cases hk : k ∈ S
        · exact (hF.2.2.2.2 k i (ω k) (ω i)).1 (hS k hk i (Ne.symm hki))
        · exact hin i hi k hk hki
  unfold Φ Φin
  rw [hset]
  by_cases h1 : ω ∈ F.passIn Sᶜ <;> by_cases h2 : ω ∈ F.passSet S
  · rw [Set.indicator_of_mem (Set.mem_inter h1 h2), Set.indicator_of_mem h1, Set.indicator_of_mem h2]; simp
  · rw [Set.indicator_of_notMem (fun h => h2 h.2), Set.indicator_of_notMem h2]; simp
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem h1]; simp
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem h1]; simp

include hB1

/-- (7.3) integrated against a function `g` that does not read `ω_S`:
`∫ M_τ(dω) g = ∫ N^{Sᶜ}_τ(dω_{Sᶜ}) Z_S(τ; ω_{Sᶜ}) g`. -/
theorem split_integral (τ : I ≃ J) (S : Finset I) {g : (I → P) → ℝ≥0∞} (hgm : Measurable g)
    (hg : ∀ x y : I → P, (∀ i ∉ S, x i = y i) → g x = g y) (x : I → P) :
    ∫⁻ ω, F.Φ univ ω * g ω ∂F.pathMeasure τ
      = lmarginal (fun i => F.K i (τ i)) Sᶜ
          (fun ω => F.Φin Sᶜ ω * g ω * F.ZS τ S ω) x := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  have hU : Sᶜ ∪ S = (univ : Finset I) := compl_sup_eq_top
  have h := lmarginal_union (fun i => F.K i (τ i)) (fun ω => F.Φ univ ω * g ω)
    ((measurable_Φ F hF univ).mul hgm) (disjoint_compl_left : Disjoint Sᶜ S)
  rw [hU] at h
  rw [pathMeasure, lintegral_eq_lmarginal_univ x, h]
  refine congrArg (fun H => lmarginal (fun i => F.K i (τ i)) Sᶜ H x) ?_
  funext ω
  have hfun : (fun z => F.Φ univ z * g z) = fun z => (F.Φin Sᶜ z * g z) * F.Φ S z := by
    funext z; rw [Φ_univ_split F hF S z]; ring
  rw [hfun]
  have hind : ∀ x y : I → P, (∀ i ∉ S, x i = y i) →
      F.Φin Sᶜ x * g x = F.Φin Sᶜ y * g y := by
    intro x y hxy
    have hΦ : F.Φin Sᶜ x = F.Φin Sᶜ y := by
      have hs : (x ∈ F.passIn Sᶜ) ↔ (y ∈ F.passIn Sᶜ) := by
        simp only [passIn, Set.mem_setOf_eq, mem_compl]
        constructor
        · intro h i hi k hk hki; rw [← hxy i hi, ← hxy k hk]; exact h i hi k hk hki
        · intro h i hi k hk hki; rw [hxy i hi, hxy k hk]; exact h i hi k hk hki
      unfold Φin
      by_cases hx : x ∈ F.passIn Sᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hs.1 hx)]; rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hs.2 h))]
    rw [hΦ, hg x y hxy]
  rw [hB1.2.1 hind (measurable_Φ F hF S)]
  rfl


end Fiber

/-- The complete split node, taking its marginal dependency explicitly. -/
theorem node_b2_split (F : Fiber I J P) : NodeB2SplitStatement F := by
  intro hB1 hF
  refine ⟨Fiber.measurable_Φ F hF, Fiber.measurable_Φin F hF, Fiber.Φ_univ_split F hF, ?_⟩
  intro τ S g hgm hg x
  exact Fiber.split_integral F hF hB1 τ S hgm hg x

end SFLean.Surgery
