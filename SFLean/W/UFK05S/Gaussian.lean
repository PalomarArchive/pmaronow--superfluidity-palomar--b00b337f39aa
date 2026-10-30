module

public import SFLean.W.HFKA03.Kernels
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.UFK05S

open SFLean.Full.Contrib.BHYP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gaussianDensity_pdf (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    gaussianDensity ι (fun _ => 1) t x y =
      ∏ i, gaussianPDFReal (x i) ⟨2 * t.val, (mul_pos (by norm_num) t.property).le⟩ (y i) := by
  unfold gaussianDensity gaussianPDFReal
  apply Finset.prod_congr rfl
  intro i _
  change (4 * Real.pi * 1 * t.val).rpow (-1 / 2) *
      Real.exp (-(y i - x i)^2 / (4 * 1 * t.val)) =
    (Real.sqrt (2 * Real.pi * (2 * t.val)))⁻¹ *
      Real.exp (-(y i - x i)^2 / (2 * (2 * t.val)))
  rw [show 2 * Real.pi * (2 * t.val) = 4 * Real.pi * 1 * t.val by ring,
    show 2 * (2 * t.val) = 4 * 1 * t.val by ring, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by have ht := t.property; positivity)]
  congr 2
  norm_num

omit [DecidableEq ι] in
theorem gaussianDensity_symm (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    gaussianDensity ι (fun _ => 1) t x y =
      gaussianDensity ι (fun _ => 1) t y x := by
  unfold gaussianDensity
  apply Finset.prod_congr rfl
  intro i _
  rw [show (y i - x i)^2 = (x i - y i)^2 by ring]

omit [DecidableEq ι] in
theorem gaussianDensity_integrable (t : Defs.Paths.Duration) (x : Euclidean ι) :
    Integrable (fun y => gaussianDensity ι (fun _ => 1) t x y) (euclideanLaw ι) := by
  rw [show euclideanLaw ι = (volume : Measure (Euclidean ι)) from
    (EuclideanSpace.basisFun ι ℝ).addHaar_eq_volume]
  apply (PiLp.volume_preserving_toLp ι).integrable_comp
    ((HFKA03.gaussianDensity_continuous (fun _ => 1) t).measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable |>.mp
  rw [show (volume : Measure (ι → ℝ)) = Measure.pi (fun _ => (volume : Measure ℝ))
    from rfl]
  simpa only [Function.comp_def, id_eq, gaussianDensity_pdf, PiLp.toLp_apply] using
    (Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
      (fun i => integrable_gaussianPDFReal (x i)
        ⟨2 * t.val, (mul_pos (by norm_num) t.property).le⟩))

omit [DecidableEq ι] in
theorem gaussianDensity_integral (t : Defs.Paths.Duration) (x : Euclidean ι) :
    (∫ y, gaussianDensity ι (fun _ => 1) t x y ∂euclideanLaw ι) = 1 := by
  rw [show euclideanLaw ι = (volume : Measure (Euclidean ι)) from
    (EuclideanSpace.basisFun ι ℝ).addHaar_eq_volume,
    ← (PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  simp only [gaussianDensity_pdf]
  rw [show (volume : Measure (ι → ℝ)) = Measure.pi (fun _ => (volume : Measure ℝ))
    from rfl, integral_fintype_prod_eq_prod]
  have hv : (⟨2 * t.val, (mul_pos (by norm_num) t.property).le⟩ : NNReal) ≠ 0 := by
    apply ne_of_gt
    change 0 < 2 * t.val
    exact mul_pos (by norm_num) t.property
  simp only [integral_gaussianPDFReal_eq_one _ hv, Finset.prod_const_one]

end SFLean.Full.W.UFK05S
