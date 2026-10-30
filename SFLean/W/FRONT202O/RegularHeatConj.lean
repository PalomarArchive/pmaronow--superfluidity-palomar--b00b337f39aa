module

public import OAI.Analysis.HardSphere.Geometry.KilledEigenvector
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! The regularized heat commutes with unitary conjugation. -/

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.FRONT202O
open OAI.HardSphere

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem conjStarAlgEquiv_continuous (e : E ≃ₗᵢ[ℂ] F) :
    Continuous e.conjStarAlgEquiv := by
  apply AddMonoidHomClass.continuous_of_bound e.conjStarAlgEquiv 1
  intro x
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.norm_map]
  calc ‖x (e.symm y)‖ ≤ ‖x‖ * ‖e.symm y‖ := x.le_opNorm _
    _ = ‖x‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]

theorem regularHeat_conj (e : E ≃ₗᵢ[ℂ] F) (R : E →L[ℂ] E) (hR : IsSelfAdjoint R) (t : ℝ) :
    e.conjStarAlgEquiv (regularHeat R t) = regularHeat (e.conjStarAlgEquiv R) t := by
  unfold regularHeat
  split_ifs with ht
  · exact StarAlgHomClass.map_cfc (S := ℂ) e.conjStarAlgEquiv (heatScalar t) R
      (hf := (heatScalar_smooth t).continuous.continuousOn)
      (hφ := conjStarAlgEquiv_continuous e)
  · exact map_one _

/-- Pointwise form of the conjugation identity. -/
theorem regularHeat_conj_apply (e : E ≃ₗᵢ[ℂ] F) (R : E →L[ℂ] E) (hR : IsSelfAdjoint R)
    (S : F →L[ℂ] F) (hS : ∀ g, S (e g) = e (R g)) (t : ℝ) (g : E) :
    regularHeat S t (e g) = e (regularHeat R t g) := by
  have hc : e.conjStarAlgEquiv R = S := by
    ext1 y
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    have := hS (e.symm y)
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    exact this.symm
  have h := congrArg (fun T : F →L[ℂ] F => T (e g)) (regularHeat_conj e R hR t)
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, hc] at h
  exact h.symm

end SFLean.Full.W.FRONT202O
