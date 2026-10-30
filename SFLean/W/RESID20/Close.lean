module

public import SFLean.W.RESID20.Torus
public import SFLean.W.RESID20.Matrix

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID20
open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

attribute [local irreducible] mixedFieldKernel symmetricMixedKernel

theorem symmetricMixedKernel_reverse (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ τ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    symmetricMixedKernel a W u.val σ τ X Y = symmetricMixedKernel a W u.val τ σ Y X := by
  classical
  unfold symmetricMixedKernel
  congr 1
  refine Fintype.sum_equiv (Equiv.symmEquiv (Fin a.q.N) (Fin a.q.N)) _ _ ?_
  intro π
  change (if (∀ i, τ i = σ (π i)) then
      mixedFieldKernel a W u.val σ X (fun i => Y (π.symm i)) else 0) =
    if (∀ i, σ i = τ (π.symm i)) then
      mixedFieldKernel a W u.val τ Y (fun i => X (π i)) else 0
  have hp : (∀ i, τ i = σ (π i)) ↔ ∀ i, σ i = τ (π.symm i) := by
    constructor
    · intro h i
      simpa only [Equiv.apply_symm_apply] using (h (π.symm i)).symm
    · intro h i
      simpa only [Equiv.symm_apply_apply] using (h (π i)).symm
  by_cases h : ∀ i, τ i = σ (π i)
  · rw [ite_eq_left h, ite_eq_left (hp.mp h)]
    have hτ : τ = fun i => σ (π i) := funext h
    rw [hτ]
    calc
      _ = mixedFieldKernel a W u.val σ (fun i => Y (π.symm i)) X :=
        mixedFieldKernel_reverse a ha W hW u σ X _
      _ = _ := by
        simpa only [Equiv.symm_apply_apply] using
          (SFLean.Full.W.AMM29.mixedFieldKernel_relabel a W u.val σ π
            (fun i => Y (π.symm i)) X).symm
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hp.mpr hh))]

theorem symmetricMixedKernel_half_square (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (X : Start a.q.N) :
    symmetricMixedKernel a W (u.val + u.val) σ σ X X =
      ∑ τ : Assignment a.q.N (a.nstar + 1), ∫⁻ Y,
        ENNReal.ofReal (‖((symmetricMixedKernel a W u.val σ τ X Y).toReal : ℂ)‖ ^ 2)
        ∂sectorLaw a τ := by
  rw [← symmetricMixedKernel_convolution a ha W hW u.val u.val
    (mixedFieldKernel_half_convolution a ha W hW u)]
  apply Finset.sum_congr rfl
  intro τ _
  apply lintegral_congr
  intro Y
  rw [← symmetricMixedKernel_reverse a ha W hW u σ τ X Y,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (SFLean.Full.W.AMM24.symmetricMixedKernel_ne_top a W hW
      u.val u.property.le σ τ X Y), pow_two]

theorem MixedHalfConvolutionStatement_holds :
    SFLean.Full.Contrib.AMM24.MixedHalfConvolutionStatement := by
  intro a ha W hW
  let β := beta (SFLean.Full.Contrib.SUPT.native a.q)
  have hβ : 0 < β := inv_pos.mpr a.q.T.property
  let u : Duration := ⟨β / 2, div_pos hβ (by norm_num)⟩
  have hu : u.val + u.val = β := by dsimp [u]; ring
  have hm (σ : Assignment a.q.N (a.nstar + 1)) :
      Measurable (fun X : Start a.q.N => symmetricMixedKernel a W β σ σ X X) :=
    (measurable_symmetricMixedKernel a ha W hW β σ σ).comp
      (measurable_id.prodMk measurable_id)
  change (∫⁻ X, ∑ σ : Assignment a.q.N (a.nstar + 1),
    symmetricMixedKernel a W β σ σ X X
    ∂positionLaw (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N) = _
  rw [lintegral_finsetSum _ (fun σ _ => hm σ)]
  apply Finset.sum_congr rfl
  intro σ _
  calc
    _ = ∫⁻ X, symmetricMixedKernel a W β σ σ X X ∂sectorLaw a σ := by
      have hs : MeasurableSet (@colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ) :=
        (SFLean.Full.W.AMM17.geometry_colorBounds a.pathJob ha.2.2).2.2.2.2.2 σ
      symm
      exact lintegral_sectorLaw a σ hs _ (fun X hx =>
        symmetricMixedKernel_zero_of_notMem a ha W β σ σ X X hx)
    _ = _ := by
      apply lintegral_congr
      intro X
      simpa only [hu] using symmetricMixedKernel_half_square a ha W hW u σ X

end SFLean.Full.W.RESID20
