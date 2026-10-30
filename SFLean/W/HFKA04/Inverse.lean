module

public import SFLean.W.HFKA04.Jets

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA04

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem scaleJacobian_inv (κ : ι → ℝ) :
    scaleJacobian (fun i => (κ i)⁻¹) = (scaleJacobian κ)⁻¹ := by
  simp only [scaleJacobian, Real.sqrt_inv, Finset.prod_inv_distrib]

theorem scaleUnitary_inv_comp (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (f : EuclideanL2 ι) :
    scaleUnitary (fun i => (κ i)⁻¹) (fun i => inv_pos.2 (hκ i)) (scaleUnitary κ hκ f) = f := by
  have hc : (Real.sqrt (scaleJacobian κ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (scaleJacobian_pos hκ)).ne'
  apply Lp.ext
  filter_upwards [scaleUnitary_ae (fun i => (κ i)⁻¹) (fun i => inv_pos.2 (hκ i))
      (scaleUnitary κ hκ f),
    (scale_quasi (fun i => (κ i)⁻¹) (fun i => inv_pos.2 (hκ i))).ae
      (scaleUnitary_ae κ hκ f)] with x hx hy
  rw [hx, hy, scaleJacobian_inv, Real.sqrt_inv, Complex.ofReal_inv,
    inverseScale_eq κ hκ]
  change (Real.sqrt (scaleJacobian κ) : ℂ)⁻¹ *
    ((Real.sqrt (scaleJacobian κ) : ℂ) *
      f (scaleEquiv κ hκ ((scaleEquiv κ hκ).symm x))) = f x
  rw [(scaleEquiv κ hκ).apply_symm_apply, inv_mul_cancel_left₀ hc]

theorem scaleJet_inv_comp (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (u : Operators.FormJet (EuclideanL2 ι) ι) :
    scaleJet (fun i => (κ i)⁻¹) (fun i => inv_pos.2 (hκ i)) (scaleJet κ hκ u) = u := by
  apply (WithLp.ext_iff 2).mpr
  funext p
  simp only [scaleJet_apply, map_smul, scaleUnitary_inv_comp]
  cases p with
  | none => simp [jetCoefficient]
  | some i =>
    have hc : (Real.sqrt (κ i) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (hκ i)).ne'
    change (Real.sqrt ((κ i)⁻¹) : ℂ) • ((Real.sqrt (κ i) : ℂ) • _) = _
    rw [Real.sqrt_inv, Complex.ofReal_inv, smul_smul, inv_mul_cancel₀ hc, one_smul]

omit [DecidableEq ι] in
theorem scaledDomain_inv (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) :
    scaledDomain (fun i => (κ i)⁻¹) (scaledDomain κ G) = G := by
  ext x
  change diagonalScale κ (diagonalScale (fun i => (κ i)⁻¹) x) ∈ G ↔ x ∈ G
  rw [inverseScale_eq κ hκ]
  change scaleEquiv κ hκ ((scaleEquiv κ hκ).symm x) ∈ G ↔ x ∈ G
  rw [(scaleEquiv κ hκ).apply_symm_apply]

theorem scale_formDomain_iff (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (u : Operators.FormJet (EuclideanL2 ι) ι) :
    scaleJet κ hκ u ∈ euclideanFormDomain ι (scaledDomain κ G) ↔
      u ∈ euclideanFormDomain ι G := by
  refine ⟨fun hu => ?_, scale_formDomain κ hκ G⟩
  have h := scale_formDomain (fun i => (κ i)⁻¹) (fun i => inv_pos.2 (hκ i))
    (scaledDomain κ G) hu
  rwa [scaleJet_inv_comp, scaledDomain_inv κ hκ] at h

theorem scaleJet_symm_formDomain (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) {u : Operators.FormJet (EuclideanL2 ι) ι}
    (hu : u ∈ euclideanFormDomain ι (scaledDomain κ G)) :
    (scaleJet κ hκ).symm u ∈ euclideanFormDomain ι G := by
  apply (scale_formDomain_iff κ hκ G _).mp
  simpa using hu

end SFLean.Full.W.HFKA04
