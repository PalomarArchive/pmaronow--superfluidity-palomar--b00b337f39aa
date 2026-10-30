module

public import SFLean.Proofs.Surgery.V1_Model
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! The square route, rejection rule, and the deterministic routing conditions for V1. -/
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.V1

def square : ActiveRoute geom rows :=
  ⟨⟨[⟨0, mem_univ _⟩, ⟨1, mem_univ _⟩, ⟨2, mem_univ _⟩, ⟨3, mem_univ _⟩],
    by decide⟩, by
    refine ⟨by decide, by decide, ?_⟩
    intro k hk
    have hk' : k < 4 := hk
    interval_cases k <;> norm_num [geom]⟩

def router : RouteMap geom Bool where
  route B _ := if B = ∅ then some square.toRoute else none
  skelCells _ := square.toRoute.cells

theorem square_contains (v : Fin 4) : v ∈ square.toRoute.cells := by
  fin_cases v <;> simp [square, ActiveRoute.toRoute]

theorem h5a : H5a rows router := by
  intro B hB Γ γ hγ
  by_cases h : B = ∅
  · simp only [router, h, ↓reduceIte, Option.some.injEq] at hγ
    subst γ
    intro v hv
    simp [rows, h]
  · simp [router, h] at hγ

theorem routing_nonconstant : ∃ B₁ B₂ Γ, router.route B₁ Γ ≠ router.route B₂ Γ := by
  refine ⟨∅, {0}, false, ?_⟩
  simp [router]

theorem astar_univ (Γ Γ' : Bool) : Astar router 3 univ Γ Γ' = 4 := by
  unfold Astar
  trans (univ : Finset (Fin 4)).card
  · congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨True.intro, ?_, ?_⟩
    all_goals
      refine ⟨⟨v,mem_univ _⟩, SimpleGraph.Reachable.refl _, v, square_contains v, ?_⟩
      simp [geom]
  · decide

theorem skeleton_encounter (Γ Γ' : Bool) :
    encounter geom 1 (router.skelCells Γ) (router.skelCells Γ') = 16 := by
  change encounter geom 1 square.toRoute.cells square.toRoute.cells = 16
  decide

theorem routed_encounter (B₁ B₂ : Finset (Fin 4)) (Γ Γ' : Bool) :
    JR 1 (router.route B₁ Γ) (router.route B₂ Γ') ≤ 16 := by
  by_cases h₁ : B₁ = ∅ <;> by_cases h₂ : B₂ = ∅
  all_goals simp [router, h₁, h₂, JR, encounter, square, ActiveRoute.toRoute, geom]

theorem h5c (σ : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4)) (Γ Γ' : Bool) :
    H5c router params.R params.Rc 0 Γ Γ' (vuln rows 0 σ) (bad rows 0 σ) := by
  rw [vuln_eq, bad_eq]
  change H5c router 1 3 0 Γ Γ' univ ∅
  unfold H5c
  rw [astar_univ]
  refine ⟨?_, ?_, ?_⟩
  · calc
      (routeList router univ ∅ Γ Γ').card ≤
          (univ.powerset ×ˢ univ.powerset : Finset (Finset (Fin 4) × Finset (Fin 4))).card :=
        Finset.card_image_le.trans (Finset.card_filter_le _ _)
      _ = 4 ^ 4 := by simp
  · norm_num
  · intro B₁ B₂ h₁ h₂
    simp only [skeleton_encounter, zero_mul, add_zero]
    exact_mod_cast routed_encounter B₁ B₂ Γ Γ'

theorem good_fiber : GoodFiber geom rows fiber router params := by
  refine ⟨⟨geom_laws, ?_, fiber_base⟩, mass_parameters, fiber_hypotheses, h5a⟩
  exact ⟨by decide, by decide, fun a v => (cell_rows_card a v).le⟩

end SFLean.Surgery.V1
