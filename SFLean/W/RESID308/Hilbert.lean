module

public import SFLean.Full.Operators.Fix.Reuse.OPW062.Pair
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID308

/-- A separate carrier for the norm defined by a coercive form. -/
def FormHilbert (E : Type*) := E

instance {E : Type*} [AddCommGroup E] : AddCommGroup (FormHilbert E) :=
  inferInstanceAs (AddCommGroup E)

instance {E : Type*} [AddCommGroup E] [Module ℂ E] : Module ℂ (FormHilbert E) :=
  inferInstanceAs (Module ℂ E)

open SFLean.Full.Operators.Fix.Reuse.OPW062

variable {E H I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complete weak eigenvectors identify the weighted scalar domain and polarized form. -/
theorem coercive_expansion (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ x y, B x y = star (B y x)) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hl : ∀ x, δ * ‖x‖ ^ 2 ≤ (B x x).re)
    (hu : ∀ x, (B x x).re ≤ M * ‖x‖ ^ 2)
    (j : E →L[ℂ] H) (hj : Function.Injective j) (k : HilbertBasis I ℂ H)
    (e : I → E) (w : I → ℝ) (hpos : ∀ i, 0 < w i)
    (he : ∀ i, j (e i) = k i)
    (hw : ∀ v i, B v (e i) = (w i : ℂ) * inner ℂ (j v) (k i)) :
    (∀ f, Summable (fun i => w i * ‖inner ℂ (k i) f‖ ^ 2) ↔ ∃ v, j v = f) ∧
      ∀ u v, HasSum (fun i => (w i : ℂ) *
        star (inner ℂ (k i) (j u)) * inner ℂ (k i) (j v)) (B u v) := by
  classical
  let L : E ≃ₗ[ℂ] FormHilbert E := LinearEquiv.refl ℂ E
  let core : InnerProductSpace.Core ℂ (FormHilbert E) :=
    { inner := fun x y => B (L.symm x) (L.symm y)
      conj_inner_symm := fun x y => (hs _ _).symm
      re_inner_nonneg := fun x => (mul_nonneg hδ.le (sq_nonneg _)).trans (hl _)
      add_left := fun x y z => by simp only [map_add, LinearMap.add_apply]
      smul_left := fun x y r => by simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      definite := fun x hx => by
        have ht := hl (L.symm x)
        rw [hx, Complex.zero_re] at ht
        have hh : ‖L.symm x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖L.symm x‖]
        have hz : L.symm x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (L.symm x)])
        exact L.symm.injective (by simpa using hz) }
  let : NormedAddCommGroup (FormHilbert E) := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ (FormHilbert E) := InnerProductSpace.ofCore core.toCore
  have hnorm (x : FormHilbert E) : ‖x‖ ^ 2 = (B (L.symm x) (L.symm x)).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) x
  have hbound (x : E) : ‖L x‖ ≤ Real.sqrt M * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hM.le, hnorm]
    simpa only [L.symm_apply_apply] using hu x
  have hinv (x : FormHilbert E) : ‖L.symm x‖ ≤ (Real.sqrt δ)⁻¹ * ‖x‖ := by
    apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hδ)).mp
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne', one_mul]
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hδ.le, hnorm]
    exact hl (L.symm x)
  let T : E ≃L[ℂ] FormHilbert E :=
    { L with
      continuous_toFun := (L.toLinearMap.mkContinuous _ hbound).continuous
      continuous_invFun := (L.symm.toLinearMap.mkContinuous _ hinv).continuous }
  let : CompleteSpace (FormHilbert E) :=
    (T.symm.isUniformEmbedding.completeSpace_congr T.symm.surjective).mpr inferInstance
  let J : FormHilbert E →L[ℂ] H := j.comp T.symm.toContinuousLinearMap
  let r : I → ℝ := fun i => Real.sqrt (w i)
  have hr (i) : 0 < r i := Real.sqrt_pos.mpr (hpos i)
  have hr2 (i) : r i ^ 2 = w i := Real.sq_sqrt (hpos i).le
  let v : I → FormHilbert E := fun i => (r i : ℂ)⁻¹ • T (e i)
  have hri (i) : (r i : ℂ) ≠ 0 := by exact_mod_cast (hr i).ne'
  have hcoeff (x : FormHilbert E) (i) :
      inner ℂ (v i) x = (r i : ℂ) * inner ℂ (k i) (J x) := by
    change B ((r i : ℂ)⁻¹ • e i) (T.symm x) = _
    rw [map_smulₛₗ, map_inv₀, Complex.conj_ofReal, LinearMap.smul_apply, smul_eq_mul, hs, hw]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← inner_conj_symm]
    have hi : (w i : ℂ) = (r i : ℂ) * (r i : ℂ) := by
      exact_mod_cast (show w i = r i * r i by nlinarith [hr2 i])
    rw [hi]
    dsimp only [J, ContinuousLinearMap.comp_apply]
    field_simp
    simp
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i l
    rw [hcoeff]
    change (r i : ℂ) * inner ℂ (k i) (j ((r l : ℂ)⁻¹ • e l)) = _
    rw [map_smul, he, inner_smul_right, orthonormal_iff_ite.mp k.orthonormal]
    split_ifs with h
    · subst l
      simp [hri]
    · simp
  have htotal : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hz : J x = 0 := by
      apply k.repr.injective
      ext i
      rw [HilbertBasis.repr_apply_apply, map_zero]
      have ho := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self i)) hx
      rw [hcoeff] at ho
      exact (mul_eq_zero.mp ho).resolve_left (hri i)
    have hx0 : T.symm x = 0 := hj (by simpa [J] using hz)
    have := congrArg T hx0
    simpa using this
  let V := HilbertBasis.mkOfOrthogonalEqBot hv htotal
  have hV (i) : V i = v i := congr_fun (HilbertBasis.coe_mkOfOrthogonalEqBot hv htotal) i
  have hpair (x y : FormHilbert E) : HasSum
      (fun i => (w i : ℂ) * star (inner ℂ (k i) (J x)) * inner ℂ (k i) (J y))
      (inner ℂ x y) := by
    convert V.hasSum_inner_mul_inner x y using 1
    ext i
    rw [hV, ← inner_conj_symm x, hcoeff, hcoeff, starRingEnd_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hi : (w i : ℂ) = (r i : ℂ) ^ 2 := by exact_mod_cast (hr2 i).symm
    rw [hi]
    ring
  constructor
  · intro f
    constructor
    · intro hf
      let a : I → ℂ := fun i => (r i : ℂ) * inner ℂ (k i) f
      have ha : Summable (fun i => ‖a i‖ ^ 2) := by
        convert hf using 1
        ext i
        simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hr i), mul_pow, hr2]
      have ht := (hv.orthogonalFamily.summable_iff_norm_sq_summable a).mpr ha
      obtain ⟨x, hx⟩ := ht
      refine ⟨T.symm x, ?_⟩
      have hJ : HasSum (fun i => inner ℂ (k i) f • k i) (J x) := by
        convert J.hasSum hx using 1
        ext i
        change _ = j (T.symm (a i • ((r i : ℂ)⁻¹ • T (e i))))
        simp only [map_smul, T.symm_apply_apply, he, smul_smul, a]
        congr 1
        field_simp [hri]
      exact hJ.unique (by simpa only [HilbertBasis.repr_apply_apply] using k.hasSum_repr f)
    · rintro ⟨x, rfl⟩
      have ht := ((hpair (T x) (T x)).mapL Complex.reCLM).summable
      convert ht using 1
      ext i
      change w i * ‖inner ℂ (k i) (j x)‖ ^ 2 =
        ((w i : ℂ) * star (inner ℂ (k i) (j x)) * inner ℂ (k i) (j x)).re
      rw [mul_assoc, ← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
  · intro x y
    exact hpair (T x) (T y)

end SFLean.Full.W.RESID308
