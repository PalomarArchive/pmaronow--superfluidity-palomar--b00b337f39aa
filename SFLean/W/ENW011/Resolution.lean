module

public import SFLean.Full.Entropy.Isometry

@[expose] public section

namespace SFLean.Full.W.ENW011

noncomputable section

open scoped BigOperators Topology
open SFLean.Full.Entropy

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem resolution_vector_zero {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) {i : ℕ} (hi : p i = 0) : v i = 0 := by
  exact norm_eq_zero.mp (by simpa [hi] using h.2.2.1 i)

omit [CompleteSpace E] in
theorem resolution_eigenvector {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (i : ℕ) : T (v i) = (p i : ℂ) • v i := by
  classical
  by_cases hi : p i = 0
  · simp [resolution_vector_zero h hi, hi]
  have hn : ‖v i‖ = 1 := by simpa [hi] using h.2.2.1 i
  apply (h.2.2.2.2 (v i)).unique
  convert (hasSum_ite_eq i ((p i : ℂ) • v i)) using 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [inner_self_eq_norm_sq_to_K, hn]
  · simp [hj, h.2.2.2.1 j i hj]

theorem resolution_coefficients_summable {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (y : E) :
    Summable (fun i => inner ℂ (v i) y • v i) := by
  classical
  let S : Set ℕ := {i | p i ≠ 0}
  have hv : Orthonormal ℂ (fun i : S => v i) := by
    refine ⟨?_, ?_⟩
    · intro i
      have hi : p i ≠ 0 := i.property
      simpa [hi] using h.2.2.1 i
    · intro i j hij
      exact h.2.2.2.1 i j (fun he => hij (Subtype.ext he))
  have hs : Summable (fun i : S => inner ℂ (v i) y • v i) := by
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      (hv.orthogonalFamily.summable_iff_norm_sq_summable
        (fun i => inner ℂ (v i) y)).mpr (hv.inner_products_summable y)
  have hz : Function.support (fun i => inner ℂ (v i) y • v i) ⊆ S := by
    intro i hi
    change p i ≠ 0
    intro hp
    exact hi (by simp [resolution_vector_zero h hp])
  exact ((hasSum_subtype_iff_of_support_subset hz).mp hs.hasSum).summable

theorem resolution_coefficient_tsum {T : E →L[ℂ] E} {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution T v p) (y : E) (i : ℕ) :
    inner ℂ (v i) (∑' j, inner ℂ (v j) y • v j) = inner ℂ (v i) y := by
  classical
  by_cases hi : p i = 0
  · simp [resolution_vector_zero h hi]
  have hn : ‖v i‖ = 1 := by simpa [hi] using h.2.2.1 i
  have hs := ((resolution_coefficients_summable h y).hasSum).mapL (innerSL ℂ (v i))
  have ht : HasSum (fun j => inner ℂ (v i) (inner ℂ (v j) y • v j))
      (inner ℂ (v i) y) := by
    convert (hasSum_ite_eq i (inner ℂ (v i) y)) using 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    · simp [hj, inner_smul_right, h.2.2.2.1 i j (Ne.symm hj)]
  exact hs.unique ht

theorem resolution_image_sum (B : E →L[ℂ] F) {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution (B.adjoint ∘L B) v p) (y : E) :
    HasSum (fun i => inner ℂ (v i) y • B (v i)) (B y) := by
  let s := ∑' j, inner ℂ (v j) y • v j
  have hr (i : ℕ) : inner ℂ (v i) (y - s) = 0 := by
    simp only [inner_sub_right, s, resolution_coefficient_tsum h y i, sub_self]
  have ht : (B.adjoint ∘L B) (y - s) = 0 := by
    have hh := (h.2.2.2.2 (y - s)).tsum_eq
    simpa only [hr, mul_zero, zero_smul, tsum_zero] using hh.symm
  have hb : B (y - s) = 0 := by
    have hm : y - s ∈ (B.adjoint ∘L B).ker := ht
    rw [B.ker_adjoint_comp_self] at hm
    exact hm
  have he : B s = B y := by
    rw [map_sub, sub_eq_zero] at hb
    exact hb.symm
  have hh : HasSum (fun i => inner ℂ (v i) y • B (v i)) (B s) := by
    simpa only [map_smul] using B.hasSum (resolution_coefficients_summable h y).hasSum
  exact he ▸ hh

theorem resolution_image_inner (B : E →L[ℂ] F) {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution (B.adjoint ∘L B) v p) (i j : ℕ) :
    inner ℂ (B (v i)) (B (v j)) = (p j : ℂ) * inner ℂ (v i) (v j) := by
  rw [← B.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
    resolution_eigenvector h j, inner_smul_right]

theorem resolution_image_norm (B : E →L[ℂ] F) {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution (B.adjoint ∘L B) v p) (i : ℕ) :
    ‖B (v i)‖ = Real.sqrt (p i) := by
  by_cases hi : p i = 0
  · simp [resolution_vector_zero h hi, hi]
  have hn : ‖v i‖ = 1 := by simpa [hi] using h.2.2.1 i
  rw [B.apply_norm_eq_sqrt_inner_adjoint_right, resolution_eigenvector h i,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  simp

def imageVector (B : E →L[ℂ] F) (v : ℕ → E) (p : ℕ → ℝ) (i : ℕ) : F :=
  ((Real.sqrt (p i))⁻¹ : ℂ) • B (v i)

theorem imageVector_norm (B : E →L[ℂ] F) {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution (B.adjoint ∘L B) v p) (i : ℕ) :
    ‖imageVector B v p i‖ = if p i = 0 then 0 else 1 := by
  rw [imageVector, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), resolution_image_norm B h i]
  by_cases hi : p i = 0
  · simp [hi]
  · rw [ite_eq_right hi]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (h.2.1 i) (Ne.symm hi)))

theorem imageVector_orthogonal (B : E →L[ℂ] F) {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution (B.adjoint ∘L B) v p) (i j : ℕ) (hij : i ≠ j) :
    inner ℂ (imageVector B v p i) (imageVector B v p j) = 0 := by
  simp only [imageVector, inner_smul_left, inner_smul_right,
    resolution_image_inner B h i j, h.2.2.2.1 i j hij, mul_zero]

theorem imageVector_term (B : E →L[ℂ] F) {v : ℕ → E} {p : ℕ → ℝ}
    (h : SpectralResolution (B.adjoint ∘L B) v p) (i : ℕ) (x : F) :
    ((p i : ℂ) * inner ℂ (imageVector B v p i) x) • imageVector B v p i =
      inner ℂ (v i) (B.adjoint x) • B (v i) := by
  by_cases hi : p i = 0
  · simp [imageVector, hi, resolution_vector_zero h hi]
  have hs : (Real.sqrt (p i) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (h.2.1 i) (Ne.symm hi))
  have hsq : (Real.sqrt (p i) : ℂ) ^ 2 = (p i : ℂ) := by
    exact_mod_cast Real.sq_sqrt (h.2.1 i)
  have hc : (p i : ℂ) * (Real.sqrt (p i) : ℂ)⁻¹ * (Real.sqrt (p i) : ℂ)⁻¹ = 1 := by
    calc
      _ = (Real.sqrt (p i) : ℂ) ^ 2 * (Real.sqrt (p i) : ℂ)⁻¹ *
          (Real.sqrt (p i) : ℂ)⁻¹ := by rw [hsq]
      _ = 1 := by field_simp
  simp only [imageVector, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    smul_smul, ← B.adjoint_inner_right]
  congr 1
  calc
    _ = ((p i : ℂ) * (Real.sqrt (p i) : ℂ)⁻¹ * (Real.sqrt (p i) : ℂ)⁻¹) *
        inner ℂ (v i) (B.adjoint x) := by ring
    _ = _ := by rw [hc, one_mul]

/-- Transport the complete positive spectral series through the two adjoint products. -/
theorem BBStarResolutionStatement_holds :
    SFLean.Full.Entropy.BBStarResolutionStatement (E := E) (F := F) := by
  intro B v p h
  refine ⟨imageVector B v p, h.1, h.2.1, imageVector_norm B h,
    imageVector_orthogonal B h, ?_⟩
  intro x
  simpa only [imageVector_term B h, ContinuousLinearMap.comp_apply] using
    resolution_image_sum B h (B.adjoint x)

end

end SFLean.Full.W.ENW011
