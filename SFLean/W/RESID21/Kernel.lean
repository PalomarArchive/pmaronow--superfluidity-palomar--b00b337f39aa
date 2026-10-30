module

public import SFLean.W.AMM24.KernelBounds
public import SFLean.W.AMM29.Measurable
public import SFLean.W.AMM19.Field

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID21

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Sandwich SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start)

theorem symmetricMixedKernel_right (a : Application) (W : R3 → ℝ) (u : ℝ)
    (σ τ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N)
    (ρ : Equiv.Perm (Fin a.q.N)) :
    symmetricMixedKernel a W u σ (fun i => τ (ρ i)) X (fun i => Y (ρ i)) =
      symmetricMixedKernel a W u σ τ X Y := by
  unfold symmetricMixedKernel
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight ρ)
    (fun π : Equiv.Perm (Fin a.q.N) =>
      if (∀ i, τ (ρ i) = σ (π i)) then
        mixedFieldKernel a W u σ X (fun i => Y (ρ (π.symm i))) else 0)]
  apply Finset.sum_congr rfl
  intro π _
  have hc : (∀ i, τ (ρ i) = σ ((π * ρ) i)) ↔ ∀ i, τ i = σ (π i) := by
    constructor
    · intro h i
      simpa using h (ρ.symm i)
    · intro h i
      exact h (ρ i)
  change (if (∀ i, τ (ρ i) = σ ((π * ρ) i)) then
    mixedFieldKernel a W u σ X (fun i => Y (ρ ((π * ρ).symm i))) else 0) = _
  have hy : (fun i => Y (ρ ((π * ρ).symm i))) = (fun i => Y (π.symm i)) := by
    funext i
    change Y (ρ (ρ.symm (π.symm i))) = _
    simp
  simp only [hc, hy]

set_option backward.isDefEq.respectTransparency true in
theorem measurable_symmetricMixedKernel (a : Application) (ha : a.Valid)
    (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (σ τ : Assignment a.q.N (a.nstar + 1)) :
    Measurable (fun p : Start a.q.N × Start a.q.N =>
      symmetricMixedKernel a W u σ τ p.1 p.2) := by
  have hm (π : Equiv.Perm (Fin a.q.N)) : Measurable
      (fun p : Start a.q.N × Start a.q.N =>
        if (∀ i, τ i = σ (π i)) then
          mixedFieldKernel a W u σ p.1 (fun i => p.2 (π.symm i)) else 0) := by
    by_cases h : ∀ i, τ i = σ (π i)
    · simp only [ite_eq_left h]
      have hmap : Measurable (fun p : Start a.q.N × Start a.q.N =>
          (p.1, fun i => p.2 (π.symm i))) :=
        measurable_fst.prodMk (measurable_pi_iff.mpr
          (fun i => (measurable_pi_apply (π.symm i)).comp measurable_snd))
      simpa only [Function.comp_def] using
        (SFLean.Full.W.AMM29.measurable_mixedFieldKernel a ha W hW u σ).comp hmap
    · simp only [ite_eq_right h]
      exact measurable_const
  simpa only [symmetricMixedKernel] using
    (Finset.measurable_sum Finset.univ (fun π _ => hm π)).const_mul
      (a.q.N.factorial : ℝ≥0∞)⁻¹

theorem measurable_symmetric_row (a : Application) (ha : a.Valid)
    (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (σ τ : Assignment a.q.N (a.nstar + 1)) (X : Start a.q.N) :
    Measurable (fun Y =>
      ((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ)) :=
  Complex.measurable_ofReal.comp
    (((measurable_symmetricMixedKernel a ha W hW u σ τ).comp
      (measurable_const.prodMk measurable_id)).ennreal_toReal)

end SFLean.Full.W.RESID21
