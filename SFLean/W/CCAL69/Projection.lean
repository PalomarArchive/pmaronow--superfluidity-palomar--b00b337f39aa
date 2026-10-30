module

public import SFLean.W.ARM11.Domain

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.CCAL69
open SFLean.Full.Thermal.Energy

def oldConfig {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Config (n+1)) : Config (n+1) :=
  fun i => X (SFLean.Full.W.ARM.fixZero n π i)

theorem oldConfig_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Config (n+1)) :
    oldConfig π X = Fin.cons (X 0) (fun i => Fin.tail X (π i)) :=
  SFLean.Full.W.ARM11.oldLabel_pullback_eq π X

theorem oldConfig_one {n : ℕ} (X : Config (n+1)) :
    oldConfig (1 : Equiv.Perm (Fin n)) X = X := by
  rw [oldConfig_eq]
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [Fin.tail]

theorem oldConfig_comp {n : ℕ} (π σ : Equiv.Perm (Fin n)) (X : Config (n+1)) :
    oldConfig π (oldConfig σ X) = oldConfig (σ * π) X := by
  simp only [oldConfig_eq]
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;>
    simp [Fin.tail, Equiv.Perm.mul_apply]

theorem oldConfig_preserving (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (oldConfig π) (configLaw g (n+1)) (configLaw g (n+1)) :=
  SFLean.Full.W.THW079.permuteConfig_preserving g (SFLean.Full.W.ARM.fixZero n π)

def oldPullback (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Scalar g (n+1) →L[ℂ] Scalar g (n+1) :=
  SFLean.Full.W.THW079.permutationCLM g (SFLean.Full.W.ARM.fixZero n π)

theorem oldPullback_ae (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : Scalar g (n+1)) :
    oldPullback g π u =ᵐ[configLaw g (n+1)] fun X => u (oldConfig π X) :=
  SFLean.Full.W.THW079.coe_permutationCLM g (SFLean.Full.W.ARM.fixZero n π) u

theorem oldPullback_one (g : Geometry) {n : ℕ} (u : Scalar g (n+1)) :
    oldPullback g (1 : Equiv.Perm (Fin n)) u = u := by
  apply Lp.ext
  simpa only [oldConfig_one] using oldPullback_ae g (1 : Equiv.Perm (Fin n)) u

theorem oldPullback_mul (g : Geometry) {n : ℕ} (π σ : Equiv.Perm (Fin n))
    (u : Scalar g (n+1)) :
    oldPullback g π (oldPullback g σ u) = oldPullback g (π * σ) u := by
  apply Lp.ext
  filter_upwards [oldPullback_ae g π (oldPullback g σ u),
    (oldConfig_preserving g π).quasiMeasurePreserving.ae_eq_comp
      (oldPullback_ae g σ u), oldPullback_ae g (π * σ) u] with X hπ hσ hπσ
  exact hπ.trans (hσ.trans (by
    simpa only [Function.comp_apply, oldConfig_comp] using hπσ.symm))

theorem oldPullback_inner (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n))
    (u v : Scalar g (n+1)) :
    inner ℂ (oldPullback g π u) (oldPullback g π v) = inner ℂ u v :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (oldConfig_preserving g π)).inner_map_map u v

theorem oldPullback_inner_left (g : Geometry) {n : ℕ} (π : Equiv.Perm (Fin n))
    (u v : Scalar g (n+1)) :
    inner ℂ (oldPullback g π u) v = inner ℂ u (oldPullback g π⁻¹ v) := by
  have h := oldPullback_inner g π u (oldPullback g π⁻¹ v)
  rwa [oldPullback_mul, mul_inv_cancel, oldPullback_one] at h

def oldProjection (g : Geometry) (n : ℕ) :
    Scalar g (n+1) →L[ℂ] Scalar g (n+1) :=
  (n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n), oldPullback g π

theorem oldProjection_apply (g : Geometry) (n : ℕ) (u : Scalar g (n+1)) :
    oldProjection g n u =
      (n.factorial : ℂ)⁻¹ • ∑ π : Equiv.Perm (Fin n), oldPullback g π u := by
  simp only [oldProjection, smul_apply, sum_apply]

theorem oldProjection_invariant (g : Geometry) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Scalar g (n+1)) :
    oldPullback g σ (oldProjection g n u) = oldProjection g n u := by
  simp only [oldProjection_apply, map_smul, map_sum, oldPullback_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π => oldPullback g π u)

theorem oldProjection_eq_self (g : Geometry) {n : ℕ} (u : Scalar g (n+1))
    (hu : ∀ π : Equiv.Perm (Fin n), oldPullback g π u = u) :
    oldProjection g n u = u := by
  rw [oldProjection_apply]
  simp only [hu, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

theorem oldProjection_idempotent (g : Geometry) (n : ℕ) (u : Scalar g (n+1)) :
    oldProjection g n (oldProjection g n u) = oldProjection g n u :=
  oldProjection_eq_self g _ (fun π => oldProjection_invariant g π u)

theorem oldProjection_inner (g : Geometry) (n : ℕ) (u v : Scalar g (n+1)) :
    inner ℂ (oldProjection g n u) v = inner ℂ u (oldProjection g n v) := by
  rw [oldProjection_apply, oldProjection_apply, inner_smul_left, inner_smul_right,
    inner_sum, sum_inner]
  simp only [map_inv₀, map_natCast, oldPullback_inner_left]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun π => inner ℂ u (oldPullback g π v))

theorem oldProjection_norm_sq (g : Geometry) (n : ℕ) (u : Scalar g (n+1)) :
    ‖oldProjection g n u‖ ^ 2 = (inner ℂ u (oldProjection g n u)).re := by
  change ‖oldProjection g n u‖ ^ 2 = RCLike.re (inner ℂ u (oldProjection g n u))
  simpa only [oldProjection_idempotent, inner_self_eq_norm_sq] using
    congrArg RCLike.re (oldProjection_inner g n u (oldProjection g n u))

end SFLean.Full.W.CCAL69
