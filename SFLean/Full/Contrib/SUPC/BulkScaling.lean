module

public import SFLean.Full.Contrib.SUPC.CellGeometry
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness
open Paths

def scaledCutoff (K : ℝ) (g : R3 → ℝ) : R3 → ℝ := fun x => g (K⁻¹ • x)

theorem scaledCutoff_mass (K : ℝ) (hK : 0 < K) (g : R3 → ℝ)
    (_hg : Integrable (fun x => g x ^ 2) euclideanLebesgue) :
    (∫ x, scaledCutoff K g x ^ 2 ∂euclideanLebesgue) =
      K^3*(∫ x, g x ^ 2 ∂euclideanLebesgue) := by
  have : Measure.IsAddHaarMeasure euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  simpa [scaledCutoff, smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg euclideanLebesgue (fun x => g x ^ 2) hK.le

theorem scaledCutoff_fderiv (K : ℝ) (g : R3 → ℝ) (hg : Differentiable ℝ g) (x : R3) :
    fderiv ℝ (scaledCutoff K g) x = K⁻¹ • fderiv ℝ g (K⁻¹ • x) := by
  have hc : HasFDerivAt (fun y : R3 => K⁻¹ • y)
      (K⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).const_smul K⁻¹
  unfold scaledCutoff
  change fderiv ℝ (g ∘ (fun y : R3 => K⁻¹ • y)) x = _
  rw [((hg (K⁻¹ • x)).hasFDerivAt.comp x hc).fderiv]
  simp

theorem scaledCutoff_energy (K : ℝ) (hK : 0 < K) (g : R3 → ℝ)
    (hg : Differentiable ℝ g) (hm : Integrable (fun x => g x ^ 2) euclideanLebesgue)
    (_he : Integrable (fun x => ‖fderiv ℝ g x‖^2) euclideanLebesgue)
    (_hpos : 0 < ∫ x, g x^2 ∂euclideanLebesgue) :
    cutoffEnergy (scaledCutoff K g) = cutoffEnergy g/K^2 := by
  have : Measure.IsAddHaarMeasure euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  have hgrad : (∫ x, ‖fderiv ℝ (scaledCutoff K g) x‖^2 ∂euclideanLebesgue) =
      K⁻¹^2*(K^3*(∫ x, ‖fderiv ℝ g x‖^2 ∂euclideanLebesgue)) := by
    simp_rw [scaledCutoff_fderiv K g hg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hK), mul_pow]
    rw [integral_const_mul]
    congr 1
    simpa [smul_eq_mul] using Measure.integral_comp_inv_smul_of_nonneg
      euclideanLebesgue (fun x => ‖fderiv ℝ g x‖^2) hK.le
  unfold cutoffEnergy
  rw [hgrad, scaledCutoff_mass K hK g hm]
  calc
    _ = (K^3*(K⁻¹^2*(∫ x, ‖fderiv ℝ g x‖^2 ∂euclideanLebesgue)))/
        (K^3*(∫ x, g x^2 ∂euclideanLebesgue)) := by ring
    _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 3 hK.ne')]; ring

theorem scaledCutoff_valid (q : Job) (g : R3 → ℝ) (hg : BulkCutoff q.shape g) :
    BulkCutoff (region q) (scaledCutoff (length q).val g) := by
  have : Measure.IsAddHaarMeasure euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  let K := (length q).val
  have hK : 0 < K := (length q).property
  have hcont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scaledCutoff K g) := by
    exact hg.1.comp (by fun_prop)
  have hcompact : HasCompactSupport (scaledCutoff K g) :=
    hg.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 K⁻¹ (inv_ne_zero hK.ne')))
  have hm : Integrable (fun x => scaledCutoff K g x ^ 2) euclideanLebesgue := by
    exact hg.2.2.2.2.1.comp_smul (inv_ne_zero hK.ne')
  have he : Integrable (fun x => ‖fderiv ℝ (scaledCutoff K g) x‖^2) euclideanLebesgue := by
    have hh := (hg.2.2.2.2.2.1.comp_smul (inv_ne_zero hK.ne')).const_mul (K⁻¹^2)
    apply hh.congr
    exact ae_of_all euclideanLebesgue fun x => by
      dsimp only
      rw [scaledCutoff_fderiv K g (hg.1.differentiable (by simp))]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK), mul_pow]
  refine ⟨hcont, hcompact, ?_, fun x => hg.2.2.2.1 (K⁻¹ • x), hm, he, ?_, ?_⟩
  · intro x hx
    change x ∈ tsupport (g ∘ (fun y : R3 => K⁻¹ • y)) at hx
    have hi : Continuous (fun y : R3 => K⁻¹ • y) := by fun_prop
    have hs : K⁻¹ • x ∈ tsupport g :=
      tsupport_comp_subset_preimage g hi hx
    exact ⟨K⁻¹ • x, hg.2.2.1 hs, smul_inv_smul₀ hK.ne' x⟩
  · rw [scaledCutoff_mass K hK g hg.2.2.2.2.1]
    exact mul_pos (pow_pos hK 3) hg.2.2.2.2.2.2.1
  · change SFLean.Full.Thermal.Slab.physicalVolume (native q).geometry/2 ≤ _
    rw [volume_region, scaledCutoff_mass K hK g hg.2.2.2.2.1]
    have hh := mul_le_mul_of_nonneg_left hg.2.2.2.2.2.2.2 (pow_pos hK 3).le
    simpa only [length, integerLength, K, mul_div_assoc] using hh

theorem shapeScale_orbital (q : Job) (hq : ShapeRange q) :
    ∃ g : R3 → ℝ, BulkCutoff (region q) g ∧ cutoffEnergy g ≤ 1 := by
  obtain ⟨g, hg, hbound⟩ := shape_cutoff_bound q hq
  have hK : 0 < (length q).val := (length q).property
  have hroot : Real.sqrt (cutoffEnergy g) ≤ (length q).val :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hbound
  have hnonneg : 0 ≤ cutoffEnergy g :=
    SFLean.Full.Challenge.V2.GeometryCorrespondence.cutoff_energy_nonneg g
  have he : cutoffEnergy g ≤ (length q).val^2 := by
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) hK.le).mpr hroot
    rwa [Real.sq_sqrt hnonneg] at hs
  refine ⟨scaledCutoff (length q).val g, scaledCutoff_valid q g hg, ?_⟩
  rw [scaledCutoff_energy _ hK g (hg.1.differentiable (by simp))
    hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1]
  exact (div_le_one (pow_pos hK 2)).mpr he

end SFLean.Full.Contrib.SUPC
