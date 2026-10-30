module

public import SFLean.W.UFK05S.Gaussian
public import OAI.Analysis.HardSphere.Geometry.NormSqLpIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK05S

open SFLean.Full.Contrib.BHYP

variable {ι : Type} [Fintype ι]

theorem gaussian_first_square (t : Defs.Paths.Duration) (f : EuclideanL2 ι) :
    Integrable (fun z : Euclidean ι × Euclidean ι =>
      gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.1‖^2)
      ((euclideanLaw ι).prod (euclideanLaw ι)) ∧
    (∫ z : Euclidean ι × Euclidean ι,
      gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.1‖^2
      ∂((euclideanLaw ι).prod (euclideanLaw ι))) = ‖f‖^2 := by
  let : SFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
    (Lp.memLp f)
  have hn (x y : Euclidean ι) :
      0 ≤ gaussianDensity ι (fun _ => 1) t x y * ‖f x‖^2 :=
    mul_nonneg (HFKA03.zero_gaussian_nonneg t x y) (sq_nonneg _)
  have he (x : Euclidean ι) :
      (∫ y, gaussianDensity ι (fun _ => 1) t x y * ‖f x‖^2 ∂euclideanLaw ι) =
        ‖f x‖^2 := by
    rw [integral_mul_const, gaussianDensity_integral, one_mul]
  have hm : AEStronglyMeasurable (fun z : Euclidean ι × Euclidean ι =>
      gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.1‖^2)
      ((euclideanLaw ι).prod (euclideanLaw ι)) :=
    ((HFKA03.gaussianDensity_continuous (fun _ => 1) t).measurable.mul
      (((Lp.stronglyMeasurable f).measurable.comp measurable_fst).norm.pow_const 2)).aestronglyMeasurable
  have hi : Integrable (fun z : Euclidean ι × Euclidean ι =>
      gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.1‖^2)
      ((euclideanLaw ι).prod (euclideanLaw ι)) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall (fun x =>
      (gaussianDensity_integrable t x).mul_const (‖f x‖^2)), ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _ _), he] using hf
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp_rw [he]
  simpa only [Lp.toLp_coeFn] using (OAI.HardSphere.norm_sq_toLp_eq_integral (Lp.memLp f)).symm

theorem gaussian_second_square (t : Defs.Paths.Duration) (f : EuclideanL2 ι) :
    Integrable (fun z : Euclidean ι × Euclidean ι =>
      gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.2‖^2)
      ((euclideanLaw ι).prod (euclideanLaw ι)) ∧
    (∫ z : Euclidean ι × Euclidean ι,
      gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.2‖^2
      ∂((euclideanLaw ι).prod (euclideanLaw ι))) = ‖f‖^2 := by
  let : SFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have h := gaussian_first_square t f
  have hi : Integrable (fun z : Euclidean ι × Euclidean ι =>
      gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.2‖^2)
      ((euclideanLaw ι).prod (euclideanLaw ι)) := by
    have he : (fun z : Euclidean ι × Euclidean ι =>
        gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.2‖^2) =
        (fun z : Euclidean ι × Euclidean ι =>
          gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.1‖^2) ∘ Prod.swap := by
      funext z
      dsimp only [Function.comp_def, Prod.swap]
      rw [gaussianDensity_symm t z.1 z.2]
    rw [he]
    exact integrable_swap_iff.mpr h.1
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  calc
    _ = ∫ y, ∫ x, gaussianDensity ι (fun _ => 1) t y x * ‖f y‖^2
        ∂euclideanLaw ι ∂euclideanLaw ι := by
      apply integral_congr_ae
      filter_upwards [] with y
      apply integral_congr_ae
      filter_upwards [] with x
      rw [gaussianDensity_symm t x y]
    _ = ‖f‖^2 := (integral_prod _ h.1).symm.trans h.2

theorem gaussian_kernelPair_quadratic (t : Defs.Paths.Duration)
    (k : Euclidean ι → Euclidean ι → ℂ)
    (hk : ∀ x y, ‖k x y‖ ≤ gaussianDensity ι (fun _ => 1) t x y)
    (f g : EuclideanL2 ι)
    (hi : Integrable (kernelPair (euclideanLaw ι) k f g)
      ((euclideanLaw ι).prod (euclideanLaw ι))) :
    ‖∫ z, kernelPair (euclideanLaw ι) k f g z
      ∂((euclideanLaw ι).prod (euclideanLaw ι))‖ ≤ (‖f‖^2 + ‖g‖^2) / 2 := by
  have hf := gaussian_second_square t f
  have hg := gaussian_first_square t g
  have hmajor := (hf.1.add hg.1).div_const 2
  have hb (z : Euclidean ι × Euclidean ι) :
      ‖kernelPair (euclideanLaw ι) k f g z‖ ≤
      (gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.2‖^2 +
        gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖g z.1‖^2) / 2 := by
    simp only [kernelPair, norm_mul, norm_star]
    have hd := HFKA03.zero_gaussian_nonneg t z.1 z.2
    calc
      ‖g z.1‖ * ‖k z.1 z.2‖ * ‖f z.2‖ ≤
          ‖g z.1‖ * gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.2‖ := by
        gcongr
        exact hk z.1 z.2
      _ ≤ _ := by nlinarith [mul_nonneg hd (sq_nonneg (‖f z.2‖ - ‖g z.1‖))]
  calc
    _ ≤ ∫ z, ‖kernelPair (euclideanLaw ι) k f g z‖
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Euclidean ι × Euclidean ι,
        (gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖f z.2‖^2 +
          gaussianDensity ι (fun _ => 1) t z.1 z.2 * ‖g z.1‖^2) / 2
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) :=
      integral_mono_ae hi.norm hmajor (Eventually.of_forall hb)
    _ = _ := by rw [integral_div, integral_add hf.1 hg.1, hf.2, hg.2]

end SFLean.Full.W.UFK05S
