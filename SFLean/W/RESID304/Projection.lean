module

public import SFLean.W.THW079.Configuration

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID304
open SFLean.Full.Thermal.Energy

variable {G : Type} [Group G] [Fintype G] {j : ℕ}

def pullback (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) (π : G) :
    Scalar g j →L[ℂ] Scalar g j := THW079.permutationCLM g (φ π)

theorem pullback_ae (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) (π : G)
    (f : Scalar g j) : pullback g φ π f =ᵐ[configLaw g j]
      fun X => f (THW079.permuteConfig (φ π) X) :=
  THW079.coe_permutationCLM g (φ π) f

theorem pullback_one (g : Geometry) (φ : G →* Equiv.Perm (Fin j))
    (f : Scalar g j) : pullback g φ 1 f = f := by
  apply Lp.ext
  have he := pullback_ae g φ 1 f
  simp only [map_one] at he
  exact he

theorem pullback_mul (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) (π τ : G)
    (f : Scalar g j) : pullback g φ π (pullback g φ τ f) = pullback g φ (π*τ) f := by
  apply Lp.ext
  filter_upwards [pullback_ae g φ π (pullback g φ τ f),
    (THW079.permuteConfig_preserving g (φ π)).quasiMeasurePreserving.ae_eq_comp
      (pullback_ae g φ τ f), pullback_ae g φ (π*τ) f] with X hπ hτ hπτ
  exact hπ.trans (hτ.trans (by
    rw [map_mul] at hπτ
    exact hπτ.symm))

theorem pullback_inner (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) (π : G)
    (f k : Scalar g j) :
    inner ℂ (pullback g φ π f) (pullback g φ π k) = inner ℂ f k :=
  (Lp.compMeasurePreservingₗᵢ ℂ _
    (THW079.permuteConfig_preserving g (φ π))).inner_map_map f k

def projection (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) : Scalar g j →L[ℂ] Scalar g j :=
  (Fintype.card G : ℂ)⁻¹ • ∑ π : G, pullback g φ π

theorem projection_apply (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) (f : Scalar g j) :
    projection g φ f = (Fintype.card G : ℂ)⁻¹ • ∑ π : G, pullback g φ π f := by
  simp only [projection, smul_apply, sum_apply]

theorem projection_invariant (g : Geometry) (φ : G →* Equiv.Perm (Fin j))
    (τ : G) (f : Scalar g j) : pullback g φ τ (projection g φ f) = projection g φ f := by
  simp only [projection_apply, map_smul, map_sum, pullback_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => pullback g φ π f)

theorem projection_eq_self (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) (f : Scalar g j)
    (hf : ∀ π : G, pullback g φ π f = f) : projection g φ f = f := by
  rw [projection_apply]
  simp only [hf, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)), one_smul]

theorem projection_idempotent (g : Geometry) (φ : G →* Equiv.Perm (Fin j))
    (f : Scalar g j) : projection g φ (projection g φ f) = projection g φ f :=
  projection_eq_self g φ _ (fun π => projection_invariant g φ π f)

theorem pullback_inner_left (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) (π : G)
    (f k : Scalar g j) : inner ℂ (pullback g φ π f) k = inner ℂ f (pullback g φ π⁻¹ k) := by
  have hi := pullback_inner g φ π f (pullback g φ π⁻¹ k)
  rwa [pullback_mul, mul_inv_cancel, pullback_one] at hi

theorem projection_inner (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) (f k : Scalar g j) :
    inner ℂ (projection g φ f) k = inner ℂ f (projection g φ k) := by
  rw [projection_apply, projection_apply, inner_smul_left, inner_smul_right,
    inner_sum, sum_inner]
  simp only [map_inv₀, map_natCast, pullback_inner_left]
  congr 1
  exact Equiv.sum_comp (Equiv.inv G) (fun π => inner ℂ f (pullback g φ π k))

theorem projection_norm_sq (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) (f : Scalar g j) :
    (inner ℂ f (projection g φ f)).re = ‖projection g φ f‖ ^ 2 := by
  have hi := projection_inner g φ f (projection g φ f)
  rw [projection_idempotent] at hi
  simpa [← hi] using (norm_sq_eq_re_inner (𝕜 := ℂ) (projection g φ f)).symm

theorem projection_ae (g : Geometry) (φ : G →* Equiv.Perm (Fin j)) (f : Scalar g j) :
    projection g φ f =ᵐ[configLaw g j] fun X =>
      (Fintype.card G : ℂ)⁻¹ * ∑ π : G, f (THW079.permuteConfig (φ π) X) := by
  rw [projection_apply]
  filter_upwards [Lp.coeFn_smul (Fintype.card G : ℂ)⁻¹ (∑ π : G, pullback g φ π f),
    Lp.coeFn_fun_finsetSum Finset.univ (fun π : G => pullback g φ π f),
    ae_all_iff.mpr (fun π : G => pullback_ae g φ π f)] with X h1 h2 h3
  rw [h1]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h2]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => h3 π)

end SFLean.Full.W.RESID304
