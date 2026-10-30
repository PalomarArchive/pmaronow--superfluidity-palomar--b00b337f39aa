module

public import SFLean.W.RESID21.Rows
public import SFLean.W.AMM18.Symmetric

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID21

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Sandwich SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start)

theorem colored_invariant (a : Application) (ha : a.Valid) (f : Colored a)
    (π : Equiv.Perm (Fin a.q.N)) (σ : Assignment a.q.N (a.nstar + 1)) :
    ∀ᵐ Y ∂sectorLaw a σ,
      ((colorInclusion a) f (fun i => σ (π i))) (fun i => Y (π i)) =
        ((colorInclusion a) f σ) Y := by
  let hB := SFLean.Full.W.AMM19.pathColorBounds a.pathJob ha.2.2
  let hp := SFLean.Full.W.AMM19.pathPermutationInvariant a.pathJob
  have hf := f.property
  change f.val ∈ colorSymmetric a.pathJob at hf
  rw [SFLean.Full.W.AMM18.colorSymmetric_eq a.pathJob hB hp] at hf
  have hfix : ∀ ρ, SFLean.Full.W.SDX004.coloredAction a.pathJob.geometry hB hp ρ f.val =
      f.val := (SFLean.Full.W.AMM18.average_fixed_iff _
        (SFLean.Full.W.SDX004.coloredAction_mul _ _ _) f.val).mp hf
  exact (SFLean.Full.W.AMM18.color_invariant_iff a.pathJob hB hp f.val).mpr hfix π σ

theorem reindexed_product_integrable (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ τ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) (π : Equiv.Perm (Fin a.q.N)) (f : Colored a) :
    Integrable (fun Y => ((mixedFieldKernel a W u σ X
      (fun i => Y (π.symm i))).toReal : ℂ) * ((colorInclusion a) f τ) Y) (sectorLaw a τ) := by
  exact (mixed_row_memLp a ha W hW u hu σ τ X (fun Y i => Y (π.symm i))
    (measurable_pi_iff.mpr fun i => measurable_pi_apply _)).integrable_mul
      (Lp.memLp ((colorInclusion a) f τ))

theorem reindexed_integral (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (u : ℝ) (σ : Assignment a.q.N (a.nstar + 1)) (X : Start a.q.N)
    (π : Equiv.Perm (Fin a.q.N)) (f : Colored a) :
    (∫ Y, ((mixedFieldKernel a W u σ X (fun i => Y (π.symm i))).toReal : ℂ) *
      ((colorInclusion a) f (fun i => σ (π i))) Y ∂sectorLaw a (fun i => σ (π i))) =
        ∫ Y, ((mixedFieldKernel a W u σ X Y).toReal : ℂ) *
          ((colorInclusion a) f σ) Y ∂sectorLaw a σ := by
  have hp := SFLean.Full.W.SDX004.colorRestricted_preserving a.pathJob.geometry
    (SFLean.Full.W.AMM19.pathColorBounds a.pathJob ha.2.2)
    (SFLean.Full.W.AMM19.pathPermutationInvariant a.pathJob) π σ
  have hmap : MeasurableEmbedding (SFLean.Full.W.SDX004.reindex π :
      Start a.q.N → Start a.q.N) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin a.q.N => R3) π).symm.measurableEmbedding
  change MeasurePreserving (fun Y : Start a.q.N => fun i => Y (π i))
    (sectorLaw a σ) (sectorLaw a (fun i => σ (π i))) at hp
  change MeasurableEmbedding (fun Y : Start a.q.N => fun i => Y (π i)) at hmap
  rw [← hp.integral_comp hmap]
  apply integral_congr_ae
  filter_upwards [colored_invariant a ha f π σ] with Y hY
  simpa only [Equiv.apply_symm_apply, Application.pathJob, SFLean.Full.Contrib.SUPT.native] using
    congrArg (fun z => ((mixedFieldKernel a W u σ X Y).toReal : ℂ) * z) hY

theorem symmetricMixedKernel_complex (a : Application) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ τ : Assignment a.q.N (a.nstar + 1))
    (X Y : Start a.q.N) :
    ((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ) =
      (a.q.N.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin a.q.N),
        if (∀ i, τ i = σ (π i)) then
          ((mixedFieldKernel a W u σ X (fun i => Y (π.symm i))).toReal : ℂ) else 0 := by
  have hf (π : Equiv.Perm (Fin a.q.N)) :
      (if (∀ i, τ i = σ (π i)) then
        mixedFieldKernel a W u σ X (fun i => Y (π.symm i)) else 0) ≠ ⊤ := by
    split_ifs
    · exact SFLean.Full.W.AMM24.mixedFieldKernel_ne_top a W hW u hu σ X _
    · exact ENNReal.zero_ne_top
  unfold symmetricMixedKernel
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun π _ => hf π), Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  split_ifs <;> simp

theorem symmetric_integral_expand (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ τ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) (f : Colored a) :
    (∫ Y, ((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ) *
      ((colorInclusion a) f τ) Y ∂sectorLaw a τ) =
      (a.q.N.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin a.q.N),
        ∫ Y, if (∀ i, τ i = σ (π i)) then
          ((mixedFieldKernel a W u σ X (fun i => Y (π.symm i))).toReal : ℂ) *
            ((colorInclusion a) f τ) Y else 0 ∂sectorLaw a τ := by
  have he (Y : Start a.q.N) :
      ((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ) * ((colorInclusion a) f τ) Y =
        (a.q.N.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin a.q.N),
          if (∀ i, τ i = σ (π i)) then
            ((mixedFieldKernel a W u σ X (fun i => Y (π.symm i))).toReal : ℂ) *
              ((colorInclusion a) f τ) Y else 0 := by
    rw [symmetricMixedKernel_complex a W hW u hu, mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    split_ifs <;> simp
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum]
  intro π _
  by_cases h : ∀ i, τ i = σ (π i)
  · simpa only [ite_eq_left h, Application.pathJob, SFLean.Full.Contrib.SUPT.native] using
      reindexed_product_integrable a ha W hW u hu σ τ X π f
  · simp only [ite_eq_right h]
    exact integrable_zero _ _ _

theorem kernelRow_pairing_native (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) (f : Colored a) :
    inner ℂ (kernelRow a ha W hW u hu σ X) f =
      ∫ Y, ((mixedFieldKernel a W u σ X Y).toReal : ℂ) *
        ((colorInclusion a) f σ) Y ∂sectorLaw a σ := by
  rw [kernelRow_pairing]
  simp_rw [symmetric_integral_expand a ha W hW u hu]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum (π : Equiv.Perm (Fin a.q.N)) :
      (∑ τ : Assignment a.q.N (a.nstar + 1), ∫ Y,
        if (∀ i, τ i = σ (π i)) then
          ((mixedFieldKernel a W u σ X (fun i => Y (π.symm i))).toReal : ℂ) *
            ((colorInclusion a) f τ) Y else 0 ∂sectorLaw a τ) =
        ∫ Y, ((mixedFieldKernel a W u σ X Y).toReal : ℂ) *
          ((colorInclusion a) f σ) Y ∂sectorLaw a σ := by
    have hc (τ : Assignment a.q.N (a.nstar + 1)) :
        (∀ i, τ i = σ (π i)) ↔ τ = (fun i => σ (π i)) :=
      ⟨funext, fun h i => congrFun h i⟩
    rw [Finset.sum_eq_single (fun i => σ (π i))]
    · simpa [Application.pathJob, SFLean.Full.Contrib.SUPT.native] using
        reindexed_integral a ha W u σ X π f
    · intro τ _ hτ
      simp only [ite_eq_right (fun h => hτ ((hc τ).mp h)), integral_zero]
    · simp
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Nat.factorial_ne_zero a.q.N

end SFLean.Full.W.RESID21
