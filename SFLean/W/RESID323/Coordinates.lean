module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID323

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The analysis operator is continuous on the whole ambient Hilbert space. -/
def analysisMap (e : I → H) (he : Orthonormal ℂ e) :
    H →L[ℂ] lp (fun _ : I => ℂ) 2 :=
  he.orthogonalFamily.linearIsometry.toContinuousLinearMap.adjoint

theorem analysisMap_apply (e : I → H) (he : Orthonormal ℂ e) (u : H) (i : I) :
    analysisMap e he u i = inner ℂ (e i) u := by
  classical
  have h := ContinuousLinearMap.adjoint_inner_right
    he.orthogonalFamily.linearIsometry.toContinuousLinearMap
    (lp.single 2 i (1 : ℂ)) u
  simpa only [analysisMap, lp.inner_single_left, LinearIsometry.coe_toContinuousLinearMap,
    OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply, one_smul, RCLike.inner_apply,
    map_one, mul_one, one_mul] using h

theorem analysisMap_norm (e : I → H) (he : Orthonormal ℂ e) (u : H)
    (hu : u ∈ closure (Submodule.span ℂ (range e) : Set H)) :
    ‖analysisMap e he u‖ = ‖u‖ := by
  classical
  have hclosed : IsClosed {x : H | ‖analysisMap e he x‖ = ‖x‖} :=
    isClosed_eq (analysisMap e he).continuous.norm continuous_norm
  apply closure_minimal ?_ hclosed hu
  intro x hx
  have hx' : x ∈ he.orthogonalFamily.linearIsometry.toLinearMap.range := by
    have hspan : Submodule.span ℂ (range e) ≤
        he.orthogonalFamily.linearIsometry.toLinearMap.range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨lp.single 2 i 1, ?_⟩
      simp only [LinearIsometry.coe_toLinearMap,
        OrthogonalFamily.linearIsometry_apply_single,
        LinearIsometry.toSpanSingleton_apply, one_smul]
    exact hspan hx
  obtain ⟨c, rfl⟩ := hx'
  have h := congrArg (fun T => T c) he.orthogonalFamily.linearIsometry.adjoint_comp_self
  change analysisMap e he (he.orthogonalFamily.linearIsometry c) = c at h
  change ‖analysisMap e he (he.orthogonalFamily.linearIsometry c)‖ =
    ‖he.orthogonalFamily.linearIsometry c‖
  rw [h, he.orthogonalFamily.linearIsometry.norm_map]

end SFLean.Full.W.RESID323
