module

public import SFLean.Full.Thermal.Sandwich.Kernels
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate

namespace SFLean.Full.W.SDX025

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]

theorem kernel_swap_memLp {k : Y → Y → ℂ}
    (hk : MemLp (fun xy : Y × Y => k xy.1 xy.2) 2 (μ.prod μ)) :
    MemLp (fun xy : Y × Y => k xy.2 xy.1) 2 (μ.prod μ) :=
  hk.comp_measurePreserving Measure.measurePreserving_swap

theorem kernel_product_integrable {kA kB : Y → Y → ℂ}
    (hA : MemLp (fun xy : Y × Y => kA xy.1 xy.2) 2 (μ.prod μ))
    (hB : MemLp (fun xy : Y × Y => kB xy.1 xy.2) 2 (μ.prod μ)) :
    Integrable (fun xy : Y × Y => kA xy.2 xy.1 * kB xy.1 xy.2) (μ.prod μ) := by
  exact memLp_one_iff_integrable.mp ((kernel_swap_memLp hA).mul hB)

theorem kernel_slices_memLp {k : Y → Y → ℂ}
    (hk : MemLp (fun xy : Y × Y => k xy.1 xy.2) 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (k x) 2 μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  filter_upwards [hk.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

def kernelSection (μ : Measure Y) (k : Y → Y → ℂ) (x : Y) : Lp ℂ 2 μ := by
  classical
  exact if h : MemLp (k x) 2 μ then h.toLp (k x) else 0

omit [SFinite μ] in
theorem kernelSection_coe {k : Y → Y → ℂ} {x : Y} (hx : MemLp (k x) 2 μ) :
    kernelSection μ k x =ᵐ[μ] k x := by
  simpa only [kernelSection, dite_eq_left hx] using hx.coeFn_toLp

omit [SFinite μ] in
theorem toLp_norm_sq {f : Y → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

theorem kernelSection_norm_sq {k : Y → Y → ℂ}
    (hk : MemLp (fun xy : Y × Y => k xy.1 xy.2) 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, ‖kernelSection μ k x‖ ^ 2 = ∫ y, ‖k x y‖ ^ 2 ∂μ := by
  filter_upwards [kernel_slices_memLp hk] with x hx
  simpa only [kernelSection, dite_eq_left hx] using toLp_norm_sq hx

theorem kernelSection_norm_memLp {k : Y → Y → ℂ}
    (hk : MemLp (fun xy : Y × Y => k xy.1 xy.2) 2 (μ.prod μ)) :
    MemLp (fun x => ‖kernelSection μ k x‖) 2 μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  have he : (fun x => ‖kernelSection μ k x‖ ^ 2) =ᵐ[μ]
      (fun x => ∫ y, ‖k x y‖ ^ 2 ∂μ) := kernelSection_norm_sq hk
  have hm : AEStronglyMeasurable (fun x => ‖kernelSection μ k x‖) μ := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable
      hi.aestronglyMeasurable.integral_prod_right').congr
    filter_upwards [he] with x hx
    rw [← hx, Real.sqrt_sq (norm_nonneg _)]
  apply (memLp_two_iff_integrable_sq hm).mpr
  exact hi.integral_prod_left.congr he.symm

theorem memLp_tensor {f g : Y → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun xy : Y × Y => f xy.1 * g xy.2) 2 (μ.prod μ) := by
  apply (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).mpr
  have hf' := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg' := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using hf'.mul_prod hg'

theorem kernel_triple_integrable {k : Y → Y → ℂ}
    (hk : MemLp (fun xy : Y × Y => k xy.1 xy.2) 2 (μ.prod μ))
    (f g : Lp ℂ 2 μ) :
    Integrable (fun xy : Y × Y => conj (g xy.1) * k xy.1 xy.2 * f xy.2)
      (μ.prod μ) := by
  have ht := memLp_tensor (Lp.memLp g).star (Lp.memLp f)
  have hi := memLp_one_iff_integrable.mp (hk.mul ht)
  convert hi using 1
  ext xy
  simp only [Pi.mul_apply, Pi.star_apply, starRingEnd_apply, mul_assoc, mul_left_comm]

end SFLean.Full.W.SDX025
