module

public import SFLean.W.HFKA04.L2
public import SFLean.W.HFKA04.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA04

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pairScale (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    Euclidean ι × Euclidean ι ≃ᵐ Euclidean ι × Euclidean ι :=
  (scaleEquiv κ hκ).toHomeomorph.toMeasurableEquiv.prodCongr
    (scaleEquiv κ hκ).toHomeomorph.toMeasurableEquiv

theorem pairScale_map (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    Measure.map (pairScale κ hκ) ((euclideanLaw ι).prod (euclideanLaw ι)) =
      ENNReal.ofReal ((scaleJacobian κ)⁻¹ ^ 2) •
        ((euclideanLaw ι).prod (euclideanLaw ι)) := by
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  change Measure.map (Prod.map (diagonalScale κ) (diagonalScale κ)) _ = _
  rw [← map_prod_map _ _ (scale_quasi κ hκ).measurable (scale_quasi κ hκ).measurable,
    scale_map_law κ hκ, prod_smul_left, prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (scaleJacobian_pos hκ).le), ← pow_two]

theorem pairScale_integrable_iff (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (f : Euclidean ι × Euclidean ι → ℂ) :
    Integrable (fun z => f (pairScale κ hκ z)) ((euclideanLaw ι).prod (euclideanLaw ι)) ↔
      Integrable f ((euclideanLaw ι).prod (euclideanLaw ι)) := by
  change Integrable (f ∘ pairScale κ hκ) _ ↔ _
  rw [← integrable_map_equiv (pairScale κ hκ) f]
  rw [pairScale_map]
  have hJ := scaleJacobian_pos hκ
  exact integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top

theorem pairScale_integral (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (f : Euclidean ι × Euclidean ι → ℂ)
    (_hf : Integrable f ((euclideanLaw ι).prod (euclideanLaw ι))) :
    ∫ z, f (pairScale κ hκ z) ∂((euclideanLaw ι).prod (euclideanLaw ι)) =
      ((scaleJacobian κ)⁻¹ ^ 2 : ℂ) *
        ∫ z, f z ∂((euclideanLaw ι).prod (euclideanLaw ι)) := by
  rw [← integral_map_equiv (pairScale κ hκ) f, pairScale_map,
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _)]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]

theorem kernelPair_scale_ae (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (t : Defs.Paths.Duration) (f g : EuclideanL2 ι) :
    (fun z => kernelPair (euclideanLaw ι)
      (euclideanKernel ι κ G (fun _ => 0) t) f g (pairScale κ hκ z)) =ᵐ[
        (euclideanLaw ι).prod (euclideanLaw ι)]
    (fun z => ((scaleJacobian κ)⁻¹ ^ 2 : ℂ) * kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) (scaledDomain κ G) (fun _ => 0) t)
        (scaleUnitary κ hκ f) (scaleUnitary κ hκ g) z) := by
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hc : (Real.sqrt (scaleJacobian κ) : ℂ) ^ 2 = (scaleJacobian κ : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (scaleJacobian_pos hκ).le
  have hJ : (scaleJacobian κ : ℂ) ≠ 0 := by
    exact_mod_cast (scaleJacobian_pos hκ).ne'
  have hstar : star (Real.sqrt (scaleJacobian κ) : ℂ) =
      (Real.sqrt (scaleJacobian κ) : ℂ) := by simp
  filter_upwards [quasiMeasurePreserving_fst.ae (scaleUnitary_ae κ hκ g),
    quasiMeasurePreserving_snd.ae (scaleUnitary_ae κ hκ f)] with z hg hf
  dsimp only [kernelPair]
  rw [hf, hg]
  change star (g (diagonalScale κ z.1)) *
      euclideanKernel ι κ G (fun _ => 0) t (diagonalScale κ z.1) (diagonalScale κ z.2) *
        f (diagonalScale κ z.2) = _
  rw [kernel_scale κ hκ]
  simp only [star_mul, hstar]
  push_cast
  field_simp
  linear_combination -(star (g (diagonalScale κ z.1)) *
    euclideanKernel ι (fun _ => 1) (scaledDomain κ G) (fun _ => 0) t z.1 z.2 *
      f (diagonalScale κ z.2)) * hc

theorem kernelPair_transport (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (t : Defs.Paths.Duration) (f g : EuclideanL2 ι)
    (h : Integrable (kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) (scaledDomain κ G) (fun _ => 0) t)
        (scaleUnitary κ hκ f) (scaleUnitary κ hκ g))
          ((euclideanLaw ι).prod (euclideanLaw ι))) :
    Integrable (kernelPair (euclideanLaw ι) (euclideanKernel ι κ G (fun _ => 0) t) f g)
        ((euclideanLaw ι).prod (euclideanLaw ι)) ∧
      (∫ z, kernelPair (euclideanLaw ι) (euclideanKernel ι κ G (fun _ => 0) t) f g z
        ∂((euclideanLaw ι).prod (euclideanLaw ι))) =
      ∫ z, kernelPair (euclideanLaw ι)
        (euclideanKernel ι (fun _ => 1) (scaledDomain κ G) (fun _ => 0) t)
          (scaleUnitary κ hκ f) (scaleUnitary κ hκ g) z
            ∂((euclideanLaw ι).prod (euclideanLaw ι)) := by
  have hae := kernelPair_scale_ae κ hκ G t f g
  have hiInt := (pairScale_integrable_iff κ hκ _).mp ((h.const_mul _).congr hae.symm)
  refine ⟨hiInt, ?_⟩
  have hi := (pairScale_integral κ hκ
    (kernelPair (euclideanLaw ι) (euclideanKernel ι κ G (fun _ => 0) t) f g) hiInt).symm.trans
      ((integral_congr_ae hae).trans (integral_const_mul _ _))
  exact mul_left_cancel₀ (by
    exact_mod_cast pow_ne_zero 2 (inv_ne_zero (scaleJacobian_pos hκ).ne')) hi

end SFLean.Full.W.HFKA04
