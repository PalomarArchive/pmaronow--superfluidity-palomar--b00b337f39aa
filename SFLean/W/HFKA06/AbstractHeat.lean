module

public import OAI.Analysis.HardSphere.Operators.SemigroupLaplaceCommute
public import OAI.Analysis.HardSphere.Geometry.GraphLiftHeatBound

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter ContinuousLinearMap
open scoped Topology BigOperators

namespace SFLean.Full.W.HFKA06

open OAI.HardSphere

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem denseRange_self_comp_adjoint (A : E →L[ℂ] F) (hd : DenseRange A) :
    DenseRange (A.comp A.adjoint) := by
  change Dense ((A.comp A.adjoint).range : Set F)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  have hker : A.adjoint.ker = ⊥ := by
    rw [← A.orthogonal_range, ← Submodule.orthogonal_closure]
    have he : A.range.topologicalClosure = ⊤ :=
      Submodule.dense_iff_topologicalClosure_eq_top.mp hd
    rw [he, Submodule.top_orthogonal_eq_bot]
  have hr : (A.comp A.adjoint).rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.ker_self_comp_adjoint, hker]
  rw [hr, Submodule.bot_orthogonal_eq_top]

theorem self_comp_adjoint_norm_le (A : E →L[ℂ] F) (hA : ‖A‖ ≤ 1) :
    ‖A.comp A.adjoint‖ ≤ 1 := by
  calc
    _ ≤ ‖A‖ * ‖A.adjoint‖ := opNorm_comp_le _ _
    _ ≤ 1 * 1 := by
      rw [adjoint.norm_map]
      exact mul_le_mul hA hA (norm_nonneg A) zero_le_one
    _ = 1 := one_mul _

variable [Nontrivial F]

omit [Nontrivial F] in
theorem regularHeat_selfAdjoint (R : F →L[ℂ] F) (t : ℝ) :
    IsSelfAdjoint (regularHeat R t) := by
  unfold regularHeat
  split
  · exact IsSelfAdjoint.cfc
  · simp

theorem regularHeat_tendsto_zero {R : F →L[ℂ] F} (hp : R.IsPositive)
    (hn : ‖R‖ ≤ 1) (hd : DenseRange R) (f : F) :
    Tendsto (fun t : ℝ => regularHeat R t f) (𝓝 0) (𝓝 f) := by
  have hr (g : F) : Tendsto (fun t : ℝ => regularHeat R t (R g)) (𝓝 0) (𝓝 (R g)) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (g := fun t : ℝ => |t| * ‖g‖) (fun _ => norm_nonneg _) ?_ ?_
    · intro t
      by_cases ht : 0 < t
      · simpa [abs_of_pos ht, norm_sub_rev] using regularHeat_range_bound hp hn ht.le g
      · simp only [regularHeat, ite_eq_right ht, one_apply_eq_self, sub_self, norm_zero]
        positivity
    · simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const ‖g‖
  exact strong_contraction_limit_of_dense (regularHeat R) 1
    (fun t g => regularHeat_apply_contract hp hn t g) (fun _ => by simp) R hd hr f

theorem regularHeat_clamped_continuous {R : F →L[ℂ] F} (hp : R.IsPositive)
    (hn : ‖R‖ ≤ 1) (hd : DenseRange R) (f : F) :
    Continuous (fun t : ℝ => regularHeat R (max 0 t) f) := by
  apply semigroup_clamped_continuous (regularHeat R)
    (fun s t hs ht => regularHeat_add R hs ht)
    (fun t _ g => regularHeat_apply_contract hp hn t g)
  intro g
  simpa only [regularHeat_zero, one_apply_eq_self] using regularHeat_tendsto_zero hp hn hd g

theorem range_of_regularHeat_bound (A : E →L[ℂ] F) (hA : ‖A‖ ≤ 1)
    (hd : DenseRange A) (g : F) (C : ℝ)
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g‖^2 - (inner ℂ g (regularHeat (A.comp A.adjoint) t g)).re ≤ C*t) :
    ∃ u : E, A u = g ∧ ‖u‖^2 ≤ ‖g‖^2 + C := by
  apply exists_graph_lift_of_heat_bound A hA (denseRange_self_comp_adjoint A hd) g C
  intro n
  have ht : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have ht1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← regularHeat_pos _ ht]
  calc
    _ ≤ (1 / ((n : ℝ) + 1))⁻¹ * (C * (1 / ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (hb _ ht ht1) (inv_nonneg.mpr ht.le)
    _ = C := by field_simp

end SFLean.Full.W.HFKA06
