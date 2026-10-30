module

public import SFLean.Proofs.Surgery.V1_Rates

@[expose] public section

/-!
# Node V1: simultaneous non-vacuity of the fixed-fiber hypotheses
This proves the corrected four-cell, four-rows-per-cell test exactly as frozen.
All measures, checks, routes, rates, and parameters are explicitly constructed.
-/
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

/-- The full corrected V1 contract, with no hypothesis arguments. -/
theorem node_v1 : NodeV1Statement := by
  refine ⟨V1.geom, V1.rows, V1.fiber, V1.router, V1.params,
    V1.good_fiber, V1.comparison_parameters, V1.ball_bound, by decide,
    rfl, rfl, rfl, V1.cell_rows_card, ?_, V1.routing_nonconstant, ?_, ?_, ?_⟩
  · refine ⟨(0,0), (0,1), by decide, ?_, ?_⟩
    · intro h
      have hm := Set.mem_univ (true, true)
      rw [← h] at hm
      simp [V1.fiber] at hm
    · exact Set.nonempty_iff_ne_empty.mp ⟨(false, false), Or.inl rfl⟩
  · refine ⟨Equiv.refl _, false, V1.move, ?_, ?_, V1.outgoing_mass _ _⟩
    all_goals rw [V1.individual_rate]; norm_num
  · intro i j
    change 0 < V1.law {true} ∧ 0 < V1.law {false}
    rw [V1.law_true, V1.law_false]
    constructor <;> norm_num
  · refine ⟨1, 100, Real.log 4 + 1, 0, le_rfl, by norm_num [V1.rows],
      by norm_num, le_rfl, by simp, ?_, V1.h5c⟩
    norm_num [epsilon, C1, ComparisonData.G, ComparisonData.ηloc, V1.rows, V1.params]

end SFLean.Surgery
