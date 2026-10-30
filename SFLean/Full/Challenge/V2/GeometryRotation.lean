module

public import SFLean.Full.Challenge.V2.GeometryCorrespondence

@[expose] public section

/-! Orthogonal transformations preserve the canonical geometric scale. -/
noncomputable section
open Set MeasureTheory
namespace SFLean.Full.Challenge.V2.GeometryRotation
open NCRI NCRI.Paths GeometryCorrespondence

theorem rotation_preserving (Q : R3 ≃ₗᵢ[ℝ] R3) :
    MeasurePreserving Q euclideanLebesgue euclideanLebesgue := by
  simpa only [euclideanLebesgue, OrthonormalBasis.addHaar_eq_volume] using Q.measurePreserving

theorem inverse_preimage (Q : R3 ≃ₗᵢ[ℝ] R3) (Ω : Set R3) :
    Q.symm ⁻¹' Ω = Q '' Ω := by
  ext x
  constructor
  · intro hx
    exact ⟨Q.symm x, hx, Q.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_preimage, Q.symm_apply_apply] using hy

theorem shape_volume_rotation (Q : R3 ≃ₗᵢ[ℝ] R3) (Ω : Set R3) :
    shapeVolume (Q '' Ω) = shapeVolume Ω := by
  have h := (rotation_preserving Q.symm).measure_preimage_emb
    Q.symm.toHomeomorph.measurableEmbedding Ω
  rw [inverse_preimage] at h
  exact congrArg ENNReal.toReal h

theorem derivative_norm_rotation (Q : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℝ) (x : R3) :
    ‖fderiv ℝ (g ∘ Q.symm) x‖ = ‖fderiv ℝ g (Q.symm x)‖ := by
  change ‖fderiv ℝ (g ∘ Q.symm.toContinuousLinearEquiv) x‖ = _
  rw [Q.symm.toContinuousLinearEquiv.comp_right_fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ Q.symm

theorem cutoff_mass_rotation (Q : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℝ) :
    (∫ x, (g ∘ Q.symm) x ^ 2 ∂euclideanLebesgue) =
      ∫ x, g x ^ 2 ∂euclideanLebesgue :=
  (rotation_preserving Q.symm).integral_comp Q.symm.toHomeomorph.measurableEmbedding
    (fun x => g x ^ 2)

theorem cutoff_energy_rotation (Q : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℝ) :
    cutoffEnergy (g ∘ Q.symm) = cutoffEnergy g := by
  unfold cutoffEnergy
  simp_rw [derivative_norm_rotation]
  rw [(rotation_preserving Q.symm).integral_comp Q.symm.toHomeomorph.measurableEmbedding
    (fun x => ‖fderiv ℝ g x‖ ^ 2), cutoff_mass_rotation]

theorem bulk_cutoff_rotation (Q : R3 ≃ₗᵢ[ℝ] R3) (Ω : Set R3) (g : R3 → ℝ)
    (hg : BulkCutoff Ω g) : BulkCutoff (Q '' Ω) (g ∘ Q.symm) := by
  rcases hg with ⟨hd, hc, hs, hb, hi, hdi, hp, hl⟩
  have hsupport : tsupport (g ∘ Q.symm) ⊆ Q.symm ⁻¹' tsupport g :=
    closure_minimal (fun _ hx => subset_closure hx)
      ((isClosed_tsupport g).preimage Q.symm.continuous)
  have hmassInt : Integrable (fun x => (g ∘ Q.symm) x ^ 2) euclideanLebesgue :=
    (rotation_preserving Q.symm).integrable_comp_of_integrable hi
  have hderInt : Integrable (fun x => ‖fderiv ℝ (g ∘ Q.symm) x‖ ^ 2)
      euclideanLebesgue := by
    simp_rw [derivative_norm_rotation]
    exact (rotation_preserving Q.symm).integrable_comp_of_integrable hdi
  refine ⟨hd.comp Q.symm.toContinuousLinearEquiv.contDiff,
    hc.comp_homeomorph Q.symm.toHomeomorph, ?_, fun x => hb (Q.symm x),
    hmassInt, hderInt, ?_, ?_⟩
  · intro x hx
    exact ⟨Q.symm x, hs (hsupport hx), Q.apply_symm_apply x⟩
  · rwa [cutoff_mass_rotation]
  · rwa [shape_volume_rotation, cutoff_mass_rotation]

theorem energy_sets_rotation (Q : R3 ≃ₗᵢ[ℝ] R3) (Ω : Set R3) :
    {e | ∃ g, BulkCutoff (Q '' Ω) g ∧ e = cutoffEnergy g} =
      {e | ∃ g, BulkCutoff Ω g ∧ e = cutoffEnergy g} := by
  have himage : Q.symm '' (Q '' Ω) = Ω := by
    rw [← image_comp]
    simp only [Function.comp_def, Q.symm_apply_apply, image_id']
  ext e
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h := bulk_cutoff_rotation Q.symm (Q '' Ω) g hg
    rw [himage] at h
    exact ⟨g ∘ Q, h, (cutoff_energy_rotation Q.symm g).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g ∘ Q.symm, bulk_cutoff_rotation Q Ω g hg,
      (cutoff_energy_rotation Q g).symm⟩

theorem shape_scale_rotation (Q : R3 ≃ₗᵢ[ℝ] R3) (Ω : Set R3) :
    shapeScale (Q '' Ω) = shapeScale Ω := by
  unfold shapeScale
  rw [shape_volume_rotation, energy_sets_rotation]

end SFLean.Full.Challenge.V2.GeometryRotation
