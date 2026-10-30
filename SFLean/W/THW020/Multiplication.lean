module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace SFLean.Full.W.THW020

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w : α → ℝ) (hw : Measurable w) (C : ℝ) (hC : ∀ x, |w x| ≤ C)

include hw C hC in
theorem multiplier_memLp (u : Lp ℂ 2 μ) :
    MemLp (fun x => (w x : ℂ) * u x) 2 μ := by
  apply (Lp.memLp u).of_le_mul (c := C)
    ((Complex.measurable_ofReal.comp hw).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u))
  exact Eventually.of_forall fun x => by
    change ‖(w x : ℂ) * u x‖ ≤ C * ‖u x‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (u x))

def multiplierLinear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := (multiplier_memLp μ w hw C hC u).toLp (fun x => (w x : ℂ) * u x)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (multiplier_memLp μ w hw C hC (u + v)),
      Lp.coeFn_add u v,
      Lp.coeFn_add ((multiplier_memLp μ w hw C hC u).toLp _)
        ((multiplier_memLp μ w hw C hC v).toLp _),
      MemLp.coeFn_toLp (multiplier_memLp μ w hw C hC u),
      MemLp.coeFn_toLp (multiplier_memLp μ w hw C hC v)] with x h1 h2 h3 h4 h5
    simp only [h1, h2, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (multiplier_memLp μ w hw C hC (c • u)),
      Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((multiplier_memLp μ w hw C hC u).toLp _),
      MemLp.coeFn_toLp (multiplier_memLp μ w hw C hC u)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply, h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul]
    ring

def boundedMultiplier : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (multiplierLinear μ w hw C hC).mkContinuous C fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [MemLp.coeFn_toLp (multiplier_memLp μ w hw C hC u)] with x hx
    change ‖(multiplier_memLp μ w hw C hC u).toLp _ x‖ ≤ C * ‖u x‖
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem boundedMultiplier_coeFn (u : Lp ℂ 2 μ) :
    boundedMultiplier μ w hw C hC u =ᵐ[μ] fun x => (w x : ℂ) * u x :=
  MemLp.coeFn_toLp (multiplier_memLp μ w hw C hC u)

theorem boundedMultiplier_inner (u v : Lp ℂ 2 μ) :
    inner ℂ v (boundedMultiplier μ w hw C hC u) =
      ∫ x, (w x : ℂ) * inner ℂ (v x) (u x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn μ w hw C hC u] with x hx
  rw [hx, ← smul_eq_mul, inner_smul_right]

theorem boundedMultiplier_isPositive (hnonneg : ∀ x, 0 ≤ w x) :
    (boundedMultiplier μ w hw C hC).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro u
  have hd : inner ℂ u (boundedMultiplier μ w hw C hC u) =
      ((∫ x, w x * ‖u x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [boundedMultiplier_inner]
    convert (integral_complex_ofReal (μ := μ) (f := fun x => w x * ‖u x‖ ^ 2)) using 1
    congr 1
    ext x
    rw [inner_self_eq_norm_sq_to_K]
    change (w x : ℂ) * (‖u x‖ : ℂ) ^ 2 = ((w x * ‖u x‖ ^ 2 : ℝ) : ℂ)
    push_cast
    rfl
  have hd' : inner ℂ (boundedMultiplier μ w hw C hC u) u =
      ((∫ x, w x * ‖u x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hd]
    exact Complex.conj_ofReal _
  rw [hd']
  exact ⟨rfl, integral_nonneg fun x => mul_nonneg (hnonneg x) (sq_nonneg _)⟩

end SFLean.Full.W.THW020
