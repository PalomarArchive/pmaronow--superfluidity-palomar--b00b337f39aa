module

public import SFLean.W.RTW066.Geometry
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW066
open SFLean.Full.Routes

theorem finEquiv_apply {K : ℕ} [NeZero K] (v : Fin K) :
    ZMod.finEquiv K v = (v.val : ZMod K) := by
  rcases K with _ | K
  · exact (NeZero.ne 0 rfl).elim
  · exact (ZMod.natCast_zmod_val (n := K+1) v).symm

def shiftFin {K : ℕ} [NeZero K] (a : ℤ) : Fin K ≃ Fin K :=
  (ZMod.finEquiv K).toEquiv |>.trans (Equiv.addRight (a : ZMod K)) |>.trans
    (ZMod.finEquiv K).symm.toEquiv

theorem shiftFin_cast {K : ℕ} [NeZero K] (a : ℤ) (v : Fin K) :
    ((shiftFin a v).val : ZMod K) = (v.val : ZMod K) + a := by
  rw [← finEquiv_apply]
  change (ZMod.finEquiv K) ((ZMod.finEquiv K).symm
    ((ZMod.finEquiv K) v + (a : ZMod K))) = _
  rw [RingEquiv.apply_symm_apply, finEquiv_apply]

theorem root_sum_shift {K : ℕ} [NeZero K] (f : Cell K → ℝ) (ω : Noise) (s : ℕ) :
    (∑ v : Fin K × Fin K, f (project K (windingBase K (v,ω) s))) =
      ∑ v : Fin K × Fin K, f (grid (⟨s%K, Nat.mod_lt _ (NeZero.pos K)⟩,v)) := by
  let e : (Fin K × Fin K) ≃ (Fin K × Fin K) :=
    (shiftFin ⌊position ω 0 (min s (K-s))⌋).prodCongr
      (shiftFin ⌊position ω 1 (min s (K-s))⌋)
  apply (Fintype.sum_equiv e _ _ _)
  intro v
  congr 1
  apply congrArg Cell.mk
  funext i
  fin_cases i <;>
    simp [project, windingBase, grid, ofInt, intCoord, e, shiftFin_cast,
      Int.cast_add, ZMod.natCast_mod]

theorem folded_sum_le (K : ℕ) (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) :
    (∑ u ∈ Finset.range (K/2+1), ∑ s ∈ ({u,K-u} : Finset ℕ), f s) ≤
      2 * ∑ s ∈ Finset.range (K+1), f s := by
  have h1 : (∑ u ∈ Finset.range (K/2+1), f u) ≤
      ∑ s ∈ Finset.range (K+1), f s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu
      have h := Nat.div_le_self K 2
      simp only [Finset.mem_range] at hu ⊢
      omega
    · intro s hs hns
      exact hf s
  have h2 : (∑ u ∈ Finset.range (K/2+1), f (K-u)) ≤
      ∑ s ∈ Finset.range (K+1), f s := by
    apply Finset.sum_le_sum_of_injOn (s := Finset.range (K/2+1))
      (t := Finset.range (K+1)) (g := f) (fun u => K-u)
    · intro a ha b hb hab
      have h := Nat.div_le_self K 2
      have ha' : a < K/2+1 := Finset.mem_range.mp ha
      have hb' : b < K/2+1 := Finset.mem_range.mp hb
      change K-a = K-b at hab
      omega
    · intro s hs
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
      simp only [Finset.mem_range]
      omega
    · intro u hu
      rfl
    · intro u hu hnu
      exact hf u
  calc
    _ ≤ ∑ u ∈ Finset.range (K/2+1), (f u+f (K-u)) := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases h : u = K-u
      · rw [← h, Finset.insert_eq_of_mem (Finset.mem_singleton_self u), Finset.sum_singleton]
        exact le_add_of_nonneg_right (hf u)
      · rw [Finset.sum_pair h]
    _ = (∑ u ∈ Finset.range (K/2+1), f u) +
        ∑ u ∈ Finset.range (K/2+1), f (K-u) := Finset.sum_add_distrib
    _ ≤ _ := by linarith

theorem root_test_sum_le {K : ℕ} [NeZero K] (f : Cell K → ℝ)
    (hf : ∀ x, 0 ≤ f x) (ω : Noise) :
    (∑ v : Fin K × Fin K, ∑ u ∈ Finset.range (K/2+1),
      ∑ s ∈ ({u,K-u} : Finset ℕ), f (project K (windingBase K (v,ω) s))) ≤
      4 * ∑ v : TorusIndex K, f (grid v) := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin K × Fin K))), root_sum_shift]
  have h := folded_sum_le K
    (fun s => ∑ v : Fin K × Fin K, f (grid (⟨s%K, Nat.mod_lt _ (NeZero.pos K)⟩,v)))
    (by intro s; exact Finset.sum_nonneg (fun v hv => hf _))
  refine h.trans ?_
  rw [Finset.sum_range_succ]
  simp only [Nat.mod_self]
  have he : (∑ s ∈ Finset.range K,
      ∑ v : Fin K × Fin K, f (grid (⟨s%K, Nat.mod_lt _ (NeZero.pos K)⟩,v))) =
      ∑ v : TorusIndex K, f (grid v) := by
    rw [Fintype.sum_prod_type]
    symm
    simpa only [Nat.mod_eq_of_lt (Fin.isLt _)] using Fin.sum_univ_eq_sum_range
      (fun s => ∑ v : Fin K × Fin K, f (grid (⟨s%K, Nat.mod_lt _ (NeZero.pos K)⟩,v))) K
  rw [he]
  have hz : (∑ v : Fin K × Fin K, f (grid (⟨0, NeZero.pos K⟩,v))) ≤
      ∑ v : TorusIndex K, f (grid v) := by
    rw [Fintype.sum_prod_type (f := fun v : TorusIndex K => f (grid v))]
    exact Finset.single_le_sum (f := fun s : Fin K => ∑ v : Fin K × Fin K, f (grid (s,v)))
      (fun s hs => Finset.sum_nonneg (fun v hv => hf _))
      (Finset.mem_univ (⟨0,NeZero.pos K⟩ : Fin K))
  linarith

end SFLean.Full.W.RTW066
