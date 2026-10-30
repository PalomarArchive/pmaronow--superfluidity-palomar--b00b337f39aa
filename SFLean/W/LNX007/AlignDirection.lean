module

public import SFLean.Full.NCRI.AreaInputs
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

noncomputable section

namespace SFLean.Full.W.LNX007

open SFLean.Full.NCRI

theorem det_hyperplane_reflection (v : R3) (hv : v ≠ 0) :
    LinearMap.det (Submodule.reflection (ℝ ∙ v)ᗮ).toLinearMap = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hv, pow_one]

theorem norm_e3 : ‖e3‖ = 1 := by
  simp [e3, EuclideanSpace.single]

theorem first_axis_ne_zero : (EuclideanSpace.single 0 1 : R3) ≠ 0 := by
  intro h
  have := congrArg (fun x : R3 => x 0) h
  norm_num at this

theorem first_axis_reflection_fixes_e3 :
    Submodule.reflection (ℝ ∙ (EuclideanSpace.single 0 1 : R3))ᗮ e3 = e3 := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [e3, EuclideanSpace.inner_single_left]

theorem AlignDirectionStatement_holds : SFLean.Full.NCRI.AlignDirectionStatement := by
  intro n hn
  by_cases h : n = e3
  · refine ⟨LinearIsometryEquiv.refl ℝ R3, ?_, ?_⟩
    · simp [properRotation]
    · exact h
  · let H : Rotation := Submodule.reflection (ℝ ∙ (n - e3))ᗮ
    let F : Rotation := Submodule.reflection (ℝ ∙ (EuclideanSpace.single 0 1 : R3))ᗮ
    have hH : LinearMap.det H.toLinearMap = -1 :=
      det_hyperplane_reflection (n - e3) (sub_ne_zero.mpr h)
    have hF : LinearMap.det F.toLinearMap = -1 :=
      det_hyperplane_reflection _ first_axis_ne_zero
    refine ⟨H.trans F, ?_, ?_⟩
    · change LinearMap.det (F.toLinearMap.comp H.toLinearMap) = 1
      rw [LinearMap.det_comp, hF, hH]
      norm_num
    · change F (H n) = e3
      have hHn : H n = e3 := Submodule.reflection_sub (hn.trans norm_e3.symm)
      rw [hHn]
      exact first_axis_reflection_fixes_e3

end SFLean.Full.W.LNX007
