module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import SFLean.Statements.Skeleton.Geometry

@[expose] public section

/-!
# Rotations used in the finite size container estimate

The composition of two hyperplane reflections is a rotation. One reflection
carries the given unit vector to e3; the other fixes e3 and corrects orientation.
-/

noncomputable section
namespace SFLean.Skeleton

lemma q6a_norm_e3 : ‖e3‖ = 1 := by simp [e3]

lemma q6a_reflection_det (v : R3) (hv : v ≠ 0) :
    LinearMap.det (Submodule.reflection (ℝ ∙ v)ᗮ).toLinearMap = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hv]
  norm_num

lemma q6a_exists_rotation (n : R3) (hn : ‖n‖ = 1) :
    ∃ Θ : Rotation, IsRotation Θ ∧ Θ n = e3 := by
  by_cases h : n = e3
  · refine ⟨LinearMap.id, ⟨by simp, fun x => rfl⟩, ?_⟩
    simpa using h
  let A := Submodule.reflection (ℝ ∙ (n - e3))ᗮ
  let C := Submodule.reflection (ℝ ∙ e1)ᗮ
  have hA : A n = e3 := Submodule.reflection_sub (hn.trans q6a_norm_e3.symm)
  have hC : C e3 = e3 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [e1, e3, EuclideanSpace.inner_single_left]
  have he1 : e1 ≠ 0 := by
    intro he
    have hnorm : ‖e1‖ = 1 := by simp [e1]
    simp [he] at hnorm
  refine ⟨C.toLinearMap.comp A.toLinearMap, ⟨?_, ?_⟩, ?_⟩
  · rw [LinearMap.det_comp, q6a_reflection_det _ he1,
      q6a_reflection_det _ (sub_ne_zero.mpr h)]
    norm_num
  · intro x
    exact (C.norm_map (A x)).trans (A.norm_map x)
  · change C (A n) = e3
    rw [hA, hC]

end SFLean.Skeleton
