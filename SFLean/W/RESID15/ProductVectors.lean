module

public import SFLean.W.RESID15.FrameExpansion

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID15
open SFLean.Full.Entropy

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] in
theorem product_memLp (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    MemLp (fun Z : A × B => u Z.1 * v Z.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable u).comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)).aestronglyMeasurable).mpr
  simpa only [Function.comp_def, Pi.mul_apply, norm_mul, mul_pow] using
    ((Lp.memLp u).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).mul_prod
      ((Lp.memLp v).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))

def productVector (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (product_memLp μ ν u v).toLp (fun Z : A × B => u Z.1 * v Z.2)

omit [SigmaFinite μ] in
theorem productVector_coe (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    productVector μ ν u v =ᵐ[μ.prod ν] fun Z => u Z.1 * v Z.2 :=
  (product_memLp μ ν u v).coeFn_toLp

omit [SigmaFinite μ] in
theorem product_inner_integrable (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν)
    {f : A × B → ℂ} (hLp : MemLp f 2 (μ.prod ν)) :
    Integrable (fun Z : A × B => star (u Z.1 * v Z.2) * f Z) (μ.prod ν) := by
  apply (L2.integrable_inner (productVector μ ν u v) (hLp.toLp f)).congr
  filter_upwards [productVector_coe μ ν u v, hLp.coeFn_toLp] with Z hZ hf
  simp only [hZ, hf, RCLike.inner_apply, starRingEnd_apply, mul_comm]

omit [SigmaFinite μ] in
theorem product_inner_integral (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν)
    {f : A × B → ℂ} (hLp : MemLp f 2 (μ.prod ν)) :
    inner ℂ (productVector μ ν u v) (hLp.toLp f) =
      ∫ Z : A × B, star (u Z.1 * v Z.2) * f Z ∂μ.prod ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [productVector_coe μ ν u v, hLp.coeFn_toLp] with Z hZ hf
  simp only [hZ, hf, RCLike.inner_apply, starRingEnd_apply, mul_comm]

variable [MeasureTheory.IsSeparable ν]

theorem component_pair (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Hilbert ℕ)
    {f : A × B → ℂ} (hf : StronglyMeasurable f) (hLp : MemLp f 2 (μ.prod ν))
    (u : Lp ℂ 2 μ) (k : ℕ) :
    inner ℂ u (component μ ν U f hf hLp k) =
      inner ℂ (productVector μ ν u (frame U k)) (hLp.toLp f) := by
  rw [L2.inner_def, product_inner_integral]
  rw [integral_prod _ (product_inner_integrable μ ν u (frame U k) hLp)]
  apply integral_congr_ae
  filter_upwards [component_coe μ ν U hf hLp k, DEDUP15.rightSlice_coe μ ν hf hLp]
    with X hc hs
  rw [hc]
  simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hs.2] with Z hZ
  simp only [RCLike.inner_apply, starRingEnd_apply, hZ, star_mul]
  ring

end SFLean.Full.W.RESID15
