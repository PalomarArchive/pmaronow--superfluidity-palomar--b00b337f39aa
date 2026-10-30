module

public import SFLean.W.RESID222.Kernel

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID222
open SFLean.Full.Thermal.Energy

def oldConfig {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Config (n+1)) : Config (n+1) :=
  fun i => X (ARM.fixZero n π i)

theorem oldConfig_one {n : ℕ} (X : Config (n+1)) :
    oldConfig (1 : Equiv.Perm (Fin n)) X = X := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;>
    simp [oldConfig, ARM.fixZero_zero, ARM.fixZero_succ]

theorem oldConfig_comp {n : ℕ} (π τ : Equiv.Perm (Fin n)) (X : Config (n+1)) :
    oldConfig π (oldConfig τ X) = oldConfig (τ * π) X := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;>
    simp [oldConfig, ARM.fixZero_zero, ARM.fixZero_succ, Equiv.Perm.mul_apply]

def oldPullback (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Scalar g (n+1) →L[ℂ] Scalar g (n+1) := THW079.permutationCLM g (ARM.fixZero n π)

theorem oldPullback_ae (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Scalar g (n+1)) :
    oldPullback g π f =ᵐ[configLaw g (n+1)] fun X => f (oldConfig π X) :=
  THW079.coe_permutationCLM g (ARM.fixZero n π) f

theorem oldPullback_one (g : Geometry) {n : ℕ} (f : Scalar g (n+1)) :
    oldPullback g (1 : Equiv.Perm (Fin n)) f = f := by
  apply Lp.ext
  simpa only [oldConfig_one] using oldPullback_ae g (1 : Equiv.Perm (Fin n)) f

theorem oldPullback_mul (g : Geometry) {n : ℕ} (π τ : Equiv.Perm (Fin n))
    (f : Scalar g (n+1)) : oldPullback g π (oldPullback g τ f) = oldPullback g (π*τ) f := by
  apply Lp.ext
  filter_upwards [oldPullback_ae g π (oldPullback g τ f),
    (THW079.permuteConfig_preserving g (ARM.fixZero n π)).quasiMeasurePreserving.ae_eq_comp
      (oldPullback_ae g τ f), oldPullback_ae g (π*τ) f] with X hπ hτ hπτ
  exact hπ.trans (hτ.trans (by
    change f (oldConfig τ (oldConfig π X)) = _
    simpa only [oldConfig_comp] using hπτ.symm))

theorem oldPullback_inner (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n))
    (f k : Scalar g (n+1)) :
    inner ℂ (oldPullback g π f) (oldPullback g π k) = inner ℂ f k :=
  (Lp.compMeasurePreservingₗᵢ ℂ _
    (THW079.permuteConfig_preserving g (ARM.fixZero n π))).inner_map_map f k

def oldProjection (g : Geometry) (n : ℕ) : Scalar g (n+1) →L[ℂ] Scalar g (n+1) :=
  (n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n), oldPullback g π

theorem oldProjection_apply (g : Geometry) (n : ℕ) (f : Scalar g (n+1)) :
    oldProjection g n f =
      (n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n), oldPullback g π f := by
  simp only [oldProjection, smul_apply, sum_apply]

theorem oldProjection_invariant (g : Geometry) {n : ℕ} (τ : Equiv.Perm (Fin n))
    (f : Scalar g (n+1)) : oldPullback g τ (oldProjection g n f) = oldProjection g n f := by
  simp only [oldProjection_apply, map_smul, map_sum, oldPullback_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => oldPullback g π f)

theorem oldProjection_eq_self (g : Geometry) {n : ℕ} (f : Scalar g (n+1))
    (hf : ∀ π : Equiv.Perm (Fin n), oldPullback g π f = f) : oldProjection g n f = f := by
  rw [oldProjection_apply]
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

theorem oldProjection_idempotent (g : Geometry) (n : ℕ) (f : Scalar g (n+1)) :
    oldProjection g n (oldProjection g n f) = oldProjection g n f :=
  oldProjection_eq_self g _ (fun π => oldProjection_invariant g π f)

theorem oldPullback_inner_left (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n))
    (f k : Scalar g (n+1)) :
    inner ℂ (oldPullback g π f) k = inner ℂ f (oldPullback g π⁻¹ k) := by
  have h := oldPullback_inner g π f (oldPullback g π⁻¹ k)
  rwa [oldPullback_mul, mul_inv_cancel, oldPullback_one] at h

theorem oldProjection_inner (g : Geometry) (n : ℕ) (f k : Scalar g (n+1)) :
    inner ℂ (oldProjection g n f) k = inner ℂ f (oldProjection g n k) := by
  rw [oldProjection_apply, oldProjection_apply, inner_smul_left, inner_smul_right,
    inner_sum, sum_inner]
  simp only [map_inv₀, map_natCast, oldPullback_inner_left]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun π => inner ℂ f (oldPullback g π k))

theorem oldProjection_norm_sq (g : Geometry) (n : ℕ) (f : Scalar g (n+1)) :
    (inner ℂ f (oldProjection g n f)).re = ‖oldProjection g n f‖ ^ 2 := by
  have hi := oldProjection_inner g n f (oldProjection g n f)
  rw [oldProjection_idempotent] at hi
  simpa [← hi] using (norm_sq_eq_re_inner (𝕜 := ℂ) (oldProjection g n f)).symm

theorem oldProjection_ae (g : Geometry) (n : ℕ) (f : Scalar g (n+1)) :
    oldProjection g n f =ᵐ[configLaw g (n+1)] fun X =>
      (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), f (oldConfig π X) := by
  rw [oldProjection_apply]
  filter_upwards [Lp.coeFn_smul (n.factorial : ℂ)⁻¹
      (∑ π : Equiv.Perm (Fin n), oldPullback g π f),
    Lp.coeFn_fun_finsetSum Finset.univ (fun π : Equiv.Perm (Fin n) => oldPullback g π f),
    ae_all_iff.mpr (fun π : Equiv.Perm (Fin n) => oldPullback_ae g π f)] with X h1 h2 h3
  rw [h1]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h2]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => h3 π)

end SFLean.Full.W.RESID222
