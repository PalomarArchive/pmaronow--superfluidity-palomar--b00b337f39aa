module

public import SFLean.W.AMM24.KernelBounds
public import SFLean.W.AMM24.LoopNormalization
public import SFLean.W.AMM29.Measurable
public import SFLean.W.AMM17.Geometry
public import SFLean.W.SDX004.Actions

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID20

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

attribute [local irreducible] mixedFieldKernel symmetricMixedKernel sectorLaw

theorem sectorLaw_relabel (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) (π : Equiv.Perm (Fin a.q.N)) :
    MeasurePreserving (fun X : Start a.q.N => fun i => X (π i))
      (sectorLaw a σ) (sectorLaw a (fun i => σ (π i))) := by
  have h := SFLean.Full.W.SDX004.colorRestricted_preserving a.pathJob.geometry
    (SFLean.Full.W.AMM17.geometry_colorBounds a.pathJob ha.2.2)
    (SFLean.Full.W.AMM17.geometry_permutationInvariant a.pathJob) π σ
  unfold SFLean.Full.W.SDX004.reindex at h
  unfold sectorLaw
  exact h

theorem measurable_symmetricMixedKernel (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (σ τ : Assignment a.q.N (a.nstar + 1)) :
    Measurable (fun p : Start a.q.N × Start a.q.N =>
      symmetricMixedKernel a W u σ τ p.1 p.2) := by
  classical
  unfold symmetricMixedKernel
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  split_ifs
  · exact (SFLean.Full.W.AMM29.measurable_mixedFieldKernel a ha W hW u σ).comp
      (show Measurable (fun p : Start a.q.N × Start a.q.N =>
        (p.1, fun i => p.2 (π.symm i))) by fun_prop)
  · exact measurable_const

theorem factorial_average (N : ℕ) :
    (N.factorial : ℝ≥0∞)⁻¹ * (N.factorial : ℝ≥0∞) = 1 := by
  apply ENNReal.inv_mul_cancel
  · exact_mod_cast Nat.factorial_ne_zero N
  · exact ENNReal.natCast_ne_top _

theorem symmetricMixedKernel_convolution (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u v : ℝ)
    (hsplit : ∀ σ (X Z : Start a.q.N),
      (∫⁻ Y, mixedFieldKernel a W u σ X Y * mixedFieldKernel a W v σ Y Z
        ∂sectorLaw a σ) = mixedFieldKernel a W (u + v) σ X Z)
    (σ υ : Assignment a.q.N (a.nstar + 1)) (X Z : Start a.q.N) :
    (∑ τ : Assignment a.q.N (a.nstar + 1),
      ∫⁻ Y, symmetricMixedKernel a W u σ τ X Y *
        symmetricMixedKernel a W v τ υ Y Z ∂sectorLaw a τ) =
      symmetricMixedKernel a W (u + v) σ υ X Z := by
  classical
  let c : ℝ≥0∞ := (a.q.N.factorial : ℝ≥0∞)⁻¹
  have hc : c ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    exact_mod_cast Nat.factorial_ne_zero a.q.N
  have hm (τ : Assignment a.q.N (a.nstar + 1)) (π ρ : Equiv.Perm (Fin a.q.N)) :
      Measurable (fun Y : Start a.q.N =>
        (if (∀ i, τ i = σ (π i)) then
          mixedFieldKernel a W u σ X (fun i => Y (π.symm i)) else 0) *
        (if (∀ i, υ i = τ (ρ i)) then
          mixedFieldKernel a W v τ Y (fun i => Z (ρ.symm i)) else 0)) := by
    apply Measurable.mul
    · split_ifs
      · exact (SFLean.Full.W.AMM29.measurable_mixedFieldKernel a ha W hW u σ).comp
          (show Measurable (fun Y : Start a.q.N => (X, fun i => Y (π.symm i))) by fun_prop)
      · exact measurable_const
    · split_ifs
      · exact (SFLean.Full.W.AMM29.measurable_mixedFieldKernel a ha W hW v τ).of_uncurry_right
      · exact measurable_const
  have he (τ : Assignment a.q.N (a.nstar + 1)) (Y : Start a.q.N) :
      symmetricMixedKernel a W u σ τ X Y * symmetricMixedKernel a W v τ υ Y Z =
        c * c * ∑ π : Equiv.Perm (Fin a.q.N), ∑ ρ : Equiv.Perm (Fin a.q.N),
          (if (∀ i, τ i = σ (π i)) then
            mixedFieldKernel a W u σ X (fun i => Y (π.symm i)) else 0) *
          (if (∀ i, υ i = τ (ρ i)) then
            mixedFieldKernel a W v τ Y (fun i => Z (ρ.symm i)) else 0) := by
    unfold symmetricMixedKernel
    rw [mul_mul_mul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rfl
  simp_rw [he, lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc hc),
    lintegral_finsetSum _ (fun π _ => Finset.measurable_sum _ (fun ρ _ => hm _ π ρ)),
    lintegral_finsetSum _ (fun ρ _ => hm _ _ ρ)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hone (π ρ : Equiv.Perm (Fin a.q.N)) :
      (∑ τ : Assignment a.q.N (a.nstar + 1), ∫⁻ Y,
        (if (∀ i, τ i = σ (π i)) then
          mixedFieldKernel a W u σ X (fun i => Y (π.symm i)) else 0) *
        (if (∀ i, υ i = τ (ρ i)) then
          mixedFieldKernel a W v τ Y (fun i => Z (ρ.symm i)) else 0)
          ∂sectorLaw a τ) =
        if (∀ i, υ i = σ ((π * ρ) i)) then
          mixedFieldKernel a W (u + v) σ X (fun i => Z ((π * ρ).symm i)) else 0 := by
    rw [Finset.sum_eq_single (fun i => σ (π i))]
    · simp only [ite_true, forall_true_iff]
      by_cases hh : ∀ i, υ i = σ (π (ρ i))
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hh, forall_true_iff, ite_true]
        have hp := sectorLaw_relabel a ha σ π
        have hmeas : Measurable (fun Y : Start a.q.N =>
            mixedFieldKernel a W u σ X (fun i => Y (π.symm i)) *
            mixedFieldKernel a W v (fun i => σ (π i)) Y (fun i => Z (ρ.symm i))) :=
          ((SFLean.Full.W.AMM29.measurable_mixedFieldKernel a ha W hW u σ).comp
            (show Measurable (fun Y : Start a.q.N => (X, fun i => Y (π.symm i))) by fun_prop)).mul
            (SFLean.Full.W.AMM29.measurable_mixedFieldKernel a ha W hW v _).of_uncurry_right
        rw [← hp.lintegral_comp hmeas]
        have hrel (Y : Start a.q.N) :
            mixedFieldKernel a W v (fun i => σ (π i)) (fun i => Y (π i))
              (fun i => Z (ρ.symm i)) =
            mixedFieldKernel a W v σ Y (fun i => Z ((π * ρ).symm i)) := by
          have he : (fun i => Z ((π * ρ).symm (π i))) =
              (fun i => Z (ρ.symm i)) := by
            funext i
            congr 1
            apply (π * ρ).injective
            simp only [Equiv.apply_symm_apply, Equiv.Perm.coe_mul, Function.comp_apply]
          have h := SFLean.Full.W.AMM29.mixedFieldKernel_relabel a W v σ π Y
            (fun i => Z ((π * ρ).symm i))
          rw [he] at h
          exact h
        simpa only [Equiv.apply_symm_apply, hrel] using
          hsplit σ X (fun i => Z ((π * ρ).symm i))
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hh, ite_false,
          mul_zero, lintegral_zero]
    · intro τ _ hτ
      have hh : ¬∀ i, τ i = σ (π i) := fun h => hτ (funext h)
      simp only [hh, ite_false, zero_mul, lintegral_zero]
    · simp
  conv_lhs =>
    arg 2
    arg 2
    intro π
    rw [Finset.sum_comm]
  simp_rw [hone]
  have hsum (π : Equiv.Perm (Fin a.q.N)) :
      (∑ ρ : Equiv.Perm (Fin a.q.N),
        if (∀ i, υ i = σ ((π * ρ) i)) then
          mixedFieldKernel a W (u + v) σ X (fun i => Z ((π * ρ).symm i)) else 0) =
      ∑ ρ : Equiv.Perm (Fin a.q.N),
        if (∀ i, υ i = σ (ρ i)) then
          mixedFieldKernel a W (u + v) σ X (fun i => Z (ρ.symm i)) else 0 :=
    Equiv.sum_comp (Equiv.mulLeft π)
      (fun ρ : Equiv.Perm (Fin a.q.N) =>
        if (∀ i, υ i = σ (ρ i)) then
          mixedFieldKernel a W (u + v) σ X (fun i => Z (ρ.symm i)) else 0)
  simp_rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  unfold symmetricMixedKernel
  change c * c * ((a.q.N.factorial : ℝ≥0∞) * _) = c * _
  rw [← mul_assoc, mul_assoc c c, factorial_average, mul_one]

end SFLean.Full.W.RESID20
