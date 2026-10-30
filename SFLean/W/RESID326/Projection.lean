module

public import SFLean.W.THW079.FillingMap
public import SFLean.Full.Contrib.RESID221.HalfRows
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID326
open SFLean.Full.Thermal.Energy

theorem permutationCLM_one (g : Geometry) {j : ℕ} (f : Scalar g j) :
    THW079.permutationCLM g (1 : Equiv.Perm (Fin j)) f = f := by
  apply Lp.ext
  filter_upwards [THW079.coe_permutationCLM g (1 : Equiv.Perm (Fin j)) f] with X hX
  exact hX

theorem permutationCLM_inner (g : Geometry) {j : ℕ} (π : Equiv.Perm (Fin j))
    (f k : Scalar g j) :
    inner ℂ (THW079.permutationCLM g π f) (THW079.permutationCLM g π k) =
      inner ℂ f k :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (THW079.permuteConfig_preserving g π)).inner_map_map f k

theorem permutationCLM_inner_left (g : Geometry) {j : ℕ} (π : Equiv.Perm (Fin j))
    (f k : Scalar g j) :
    inner ℂ (THW079.permutationCLM g π f) k =
      inner ℂ f (THW079.permutationCLM g π⁻¹ k) := by
  have h := permutationCLM_inner g π f (THW079.permutationCLM g π⁻¹ k)
  rwa [THW079.permutationCLM_comp, mul_inv_cancel, permutationCLM_one] at h

/-- The full finite permutation average on the labelled scalar space. -/
def boseProjection (g : Geometry) (j : ℕ) : Scalar g j →L[ℂ] Scalar g j :=
  (j.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin j), THW079.permutationCLM g π

theorem boseProjection_apply (g : Geometry) (j : ℕ) (f : Scalar g j) :
    boseProjection g j f =
      (j.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin j), THW079.permutationCLM g π f := by
  simp only [boseProjection, smul_apply, sum_apply]

theorem boseProjection_invariant (g : Geometry) {j : ℕ} (τ : Equiv.Perm (Fin j))
    (f : Scalar g j) :
    THW079.permutationCLM g τ (boseProjection g j f) = boseProjection g j f := by
  simp only [boseProjection_apply, map_smul, map_sum, THW079.permutationCLM_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => THW079.permutationCLM g π f)

theorem boseProjection_eq_self (g : Geometry) {j : ℕ} (f : Scalar g j)
    (hf : ∀ π : Equiv.Perm (Fin j), THW079.permutationCLM g π f = f) :
    boseProjection g j f = f := by
  rw [boseProjection_apply]
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_smul]

theorem boseProjection_idempotent (g : Geometry) (j : ℕ) (f : Scalar g j) :
    boseProjection g j (boseProjection g j f) = boseProjection g j f :=
  boseProjection_eq_self g _ (fun π => boseProjection_invariant g π f)

theorem boseProjection_inner (g : Geometry) (j : ℕ) (f k : Scalar g j) :
    inner ℂ (boseProjection g j f) k = inner ℂ f (boseProjection g j k) := by
  rw [boseProjection_apply, boseProjection_apply, inner_smul_left, inner_smul_right,
    inner_sum, sum_inner]
  simp only [map_inv₀, map_natCast, permutationCLM_inner_left]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin j)))
    (fun π => inner ℂ f (THW079.permutationCLM g π k))

theorem boseProjection_norm_sq (g : Geometry) (j : ℕ) (f : Scalar g j) :
    (inner ℂ f (boseProjection g j f)).re = ‖boseProjection g j f‖ ^ 2 := by
  have hi := boseProjection_inner g j f (boseProjection g j f)
  rw [boseProjection_idempotent] at hi
  simpa [← hi] using (norm_sq_eq_re_inner (𝕜 := ℂ) (boseProjection g j f)).symm

theorem boseProjection_ae (g : Geometry) (j : ℕ) (f : Scalar g j) :
    boseProjection g j f =ᵐ[configLaw g j] fun X =>
      (j.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin j), f (fun i => X (π i)) := by
  rw [boseProjection_apply]
  filter_upwards [Lp.coeFn_smul (j.factorial : ℂ)⁻¹
      (∑ π : Equiv.Perm (Fin j), THW079.permutationCLM g π f),
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun π : Equiv.Perm (Fin j) => THW079.permutationCLM g π f),
    ae_all_iff.mpr (fun π : Equiv.Perm (Fin j) =>
      THW079.coe_permutationCLM g π f)] with X h1 h2 h3
  rw [h1]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h2]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => h3 π)

theorem boseProjection_row {g : Geometry} {h : HeatKernelData g}
    {r t : ℝ} {j : ℕ} {W : Point → ℝ} (X : Config j) (f : Scalar g j)
    (hf : (f : Config j → ℂ) =ᵐ[configLaw g j]
      fun Y => (h.labelled r j W t X Y : ℂ)) :
    (boseProjection g j f : Config j → ℂ) =ᵐ[configLaw g j]
      Contrib.RESID221.boseKernel g h r j W t X := by
  have hπ (π : Equiv.Perm (Fin j)) :=
    (THW079.permuteConfig_preserving g π).quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [boseProjection_ae g j f, ae_all_iff.mpr hπ] with Y hY hperm
  rw [hY]
  simp only [Contrib.RESID221.boseKernel, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => hperm π)

end SFLean.Full.W.RESID326
