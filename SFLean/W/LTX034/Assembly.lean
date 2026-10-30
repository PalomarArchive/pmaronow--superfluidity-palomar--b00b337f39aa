module

public import SFLean.W.LTX034.Reversal

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX034

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem CollisionReversalAssemblyStatement_holds :
    SFLean.Full.Torus.CollisionReversalAssemblyStatement := by
  intro hrev _ hh
  obtain ⟨C, hC, hhalf⟩ := hh
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro p hp E hvalid hsep i hi j hj k hk hki l hl hlj η hη
  let A : Set (RowPath p) := {ω | ω ∈ widened p E i j ∧
    collidesOn p η ω {s | s.val ≤ 1/2}}
  let B : Set (RowPath p) := {ω | ω ∈ widened p E i j ∧
    collidesOn p η ω {s | 1/2 ≤ s.val}}
  have hsub : {ω | ω ∈ widened p E i j ∧ collidesOn p η ω univ} ⊆ A ∪ B := by
    intro ω ⟨hω, s, _, hs⟩
    rcases le_total s.val (1/2) with h | h
    · exact Or.inl ⟨hω, s, h, hs⟩
    · exact Or.inr ⟨hω, s, h, hs⟩
  have hfirst := hhalf p hp E hvalid hsep i hi j hj k hk hki l hl hlj η hη
  have hlast := second_half_bound hrev C hhalf p hp E hsep i hi j hj k hk hki l hl hlj η hη
  have hα0 : 0 ≤ p.sc.α0 := le_trans (by norm_num) hp.1.1
  have ht : 0 < p.t.val := p.t.property
  have hD : 0 < D p := lt_trans (by norm_num) hp.2.2.2.1
  have hnonneg : 0 ≤ C * p.sc.α0 * p.t.val^(-3/2 : ℝ) * D p^(-1/4 : ℝ) := by
    positivity
  calc
    (singleBridge p E i j) {ω | ω ∈ widened p E i j ∧ collidesOn p η ω univ}
        ≤ (singleBridge p E i j) (A ∪ B) := measure_mono hsub
    _ ≤ (singleBridge p E i j) A + (singleBridge p E i j) B := measure_union_le A B
    _ ≤ ENNReal.ofReal (C * p.sc.α0 * p.t.val^(-3/2 : ℝ) * D p^(-1/4 : ℝ)) +
        ENNReal.ofReal (C * p.sc.α0 * p.t.val^(-3/2 : ℝ) * D p^(-1/4 : ℝ)) :=
      add_le_add hfirst hlast
    _ = ENNReal.ofReal ((2 * C) * p.sc.α0 * p.t.val^(-3/2 : ℝ) * D p^(-1/4 : ℝ)) := by
      rw [← ENNReal.ofReal_add hnonneg hnonneg]
      congr 1
      ring

end SFLean.Full.W.LTX034
