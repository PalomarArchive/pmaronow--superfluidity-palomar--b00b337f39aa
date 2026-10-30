module

public import SFLean.W.RTW064.Refinement
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section
open SFLean.Full.Routes
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW064

theorem sum_map_flatMap {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]

theorem winding_weight_sum_le {K : ℕ} (hK : 2 ≤ K) (ω : WindingSeed K)
    (f g : Cell K → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hfg : ∀ x b, dist x b ≤ 1 → f x ≤ g b) :
    ((winding K ω).map f).sum ≤
      3 * ∑ s ∈ Finset.range K, g (project K (windingBase K ω s)) := by
  rw [winding_eq_flatMap, List.map_map, sum_map_flatMap, sum_map_range]
  calc
    _ ≤ ∑ s ∈ Finset.range K, 3 * g (project K (windingBase K ω s)) := by
      apply Finset.sum_le_sum
      intro s _
      let L := (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast
      have hlen : (L.length : ℝ) ≤ 3 := by
        exact_mod_cast refine_dropLast_length _ _ (windingBase_step K ω s)
      calc
        _ ≤ (L.map fun _ => g (project K (windingBase K ω s))).sum := by
          apply List.sum_le_sum
          intro z hz
          apply hfg
          apply project_close hK
          exact refine_close _ _ (windingBase_step K ω s) z (List.mem_of_mem_dropLast hz)
        _ = (L.length : ℝ) * g (project K (windingBase K ω s)) := by
          simp [List.map_const', List.sum_replicate, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hlen (hg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem sum_le_folded (K : ℕ) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∑ t ∈ Finset.range K, f t) ≤
      ∑ u ∈ Finset.range (K/2+1), ∑ t ∈ ({u,K-u} : Finset ℕ), f t := by
  let e : ℕ → Σ _ : ℕ, ℕ := fun t => ⟨min t (K-t),t⟩
  let S := (Finset.range (K/2+1)).sigma (fun u => ({u,K-u} : Finset ℕ))
  have he : Set.InjOn e (Finset.range K) := by
    intro s _ t _ h
    exact congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
  have hS : (Finset.range K).image e ⊆ S := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    have ht : t < K := Finset.mem_range.mp ht
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_range.mpr
      dsimp [e]
      omega
    · simp only [e, Finset.mem_insert, Finset.mem_singleton]
      omega
  calc
    _ ≤ ∑ p ∈ S, f p.2 :=
      Finset.sum_le_sum_of_injOn e he hS (fun _ _ => le_rfl) (fun p _ _ => hf p.2)
    _ = _ := Finset.sum_sigma _ _ _

end SFLean.Full.W.RTW064
