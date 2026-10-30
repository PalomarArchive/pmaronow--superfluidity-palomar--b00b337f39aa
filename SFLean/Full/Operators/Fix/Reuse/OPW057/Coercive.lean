module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace SFLean.Full.Operators.Fix.Reuse.OPW057

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Bundle a bounded Hermitian pair that is linear in its second argument. -/
def boundedHermitianForm (a : V → V → ℂ)
    (hherm : ∀ u v, a u v = star (a v u))
    (hadd : ∀ u v w, a u (v + w) = a u v + a u w)
    (hsmul : ∀ (c : ℂ) u v, a u (c • v) = c * a u v)
    (C : ℝ) (hbound : ∀ u v, ‖a u v‖ ≤ C * ‖u‖ * ‖v‖) :
    V →L⋆[ℂ] V →L[ℂ] ℂ :=
  (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) a
    (fun u v w => by
      rw [hherm, hadd, star_add, ← hherm u w, ← hherm v w])
    (fun c u v => by
      change a (c • u) v = star c * a u v
      rw [hherm, hsmul, star_mul, ← hherm u v, mul_comm])
    hadd hsmul).mkContinuous₂ C hbound

/-- A bounded Hermitian coercive form has a bounded complex-linear solution map. -/
theorem coerciveForm_inverse (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hherm : ∀ u v, B u v = star (B v u))
    (hcoer : ∀ u, δ * ‖u‖ ^ 2 ≤ (B u u).re) :
    ∃ S : V →L[ℂ] V,
      (∀ f v, B v (S f) = inner ℂ v f) ∧
      ∀ f, ‖S f‖ ≤ δ⁻¹ * ‖f‖ := by
  let T := InnerProductSpace.continuousLinearMapOfBilin B
  have hpair (u v : V) : inner ℂ (T u) v = B u v :=
    InnerProductSpace.continuousLinearMapOfBilin_apply B u v
  have hsymm : T.toLinearMap.IsSymmetric := by
    intro u v
    change inner ℂ (T u) v = inner ℂ u (T v)
    rw [hpair, hherm u v, ← hpair v u]
    exact inner_conj_symm _ _
  have hbound (u : V) : δ * ‖u‖ ≤ ‖T u‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · have hh : δ * ‖u‖ ^ 2 ≤ ‖T u‖ * ‖u‖ := calc
        δ * ‖u‖ ^ 2 ≤ (B u u).re := hcoer u
        _ ≤ ‖B u u‖ := Complex.re_le_norm _
        _ = ‖inner ℂ (T u) u‖ := congrArg norm (hpair u u).symm
        _ ≤ ‖T u‖ * ‖u‖ := norm_inner_le_norm _ _
      apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hu)).mp
      nlinarith [hh]
  have hinvbound (u : V) : ‖u‖ ≤ δ⁻¹ * ‖T u‖ :=
    (le_inv_mul_iff₀ hδ).mpr (hbound u)
  have hanti : AntilipschitzWith (⟨δ⁻¹, (inv_pos.mpr hδ).le⟩ : ℝ≥0) T :=
    ContinuousLinearMap.antilipschitz_of_bound T hinvbound
  have hker : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hanti.injective
  have hclosed : IsClosed (T.range : Set V) :=
    hanti.isClosed_range T.uniformContinuous
  have : CompleteSpace T.range := hclosed.completeSpace_coe
  have hrange : T.range = ⊤ := by
    rw [← T.range.orthogonal_orthogonal, hsymm.orthogonal_range, hker]
    exact Submodule.bot_orthogonal_eq_top
  let E := ContinuousLinearEquiv.ofBijective T hker hrange
  have hsolve (f : V) : T (E.symm f) = f :=
    ContinuousLinearEquiv.ofBijective_apply_symm_apply T hker hrange f
  refine ⟨E.symm.toContinuousLinearMap, ?_, ?_⟩
  · intro f v
    change B v (E.symm f) = inner ℂ v f
    rw [← hpair]
    calc
      inner ℂ (T v) (E.symm f) = inner ℂ v (T (E.symm f)) := hsymm v (E.symm f)
      _ = inner ℂ v f := by rw [hsolve]
  · intro f
    change ‖E.symm f‖ ≤ δ⁻¹ * ‖f‖
    simpa only [hsolve] using hinvbound (E.symm f)

end SFLean.Full.Operators.Fix.Reuse.OPW057
