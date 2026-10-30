module

public import SFLean.W.HFKA04.Scale

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA04

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scale_quasi (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    QuasiMeasurePreserving (diagonalScale κ) (euclideanLaw ι) (euclideanLaw ι) := by
  refine ⟨(SFLean.Full.W.HFKA.diagonalScale_continuous κ).measurable, ?_⟩
  rw [scale_map_law κ hκ]
  exact smul_absolutelyContinuous

omit [DecidableEq ι] in
theorem inverseScale_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    diagonalScale (fun i => (κ i)⁻¹) = (scaleEquiv κ hκ).symm := by
  funext x
  ext i
  simp [diagonalScale, Real.sqrt_inv]

theorem inverseScale_memLp {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i)
    {f : Euclidean ι → ℂ} (hf : MemLp f 2 (euclideanLaw ι)) :
    MemLp (fun x => f ((scaleEquiv κ hκ).symm x)) 2 (euclideanLaw ι) := by
  rw [← inverseScale_eq κ hκ]
  exact scale_memLp (fun i => inv_pos.2 (hκ i)) hf

def scaleL2Linear (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    EuclideanL2 ι →ₗ[ℂ] EuclideanL2 ι where
  toFun f := (scale_memLp hκ (Lp.memLp f)).toLp (fun x => f (diagonalScale κ x))
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (scale_memLp hκ (Lp.memLp (f + g))),
      Lp.coeFn_add ((scale_memLp hκ (Lp.memLp f)).toLp (fun x => f (diagonalScale κ x)))
        ((scale_memLp hκ (Lp.memLp g)).toLp (fun x => g (diagonalScale κ x))),
      MemLp.coeFn_toLp (scale_memLp hκ (Lp.memLp f)),
      MemLp.coeFn_toLp (scale_memLp hκ (Lp.memLp g)),
      (scale_quasi κ hκ).ae (Lp.coeFn_add f g)] with x h₁ h₂ h₃ h₄ h₅
    simpa only [Pi.add_apply] using h₁.trans (h₅.trans ((congrArg₂ (· + ·) h₃ h₄).symm.trans h₂.symm))
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (scale_memLp hκ (Lp.memLp (c • f))),
      Lp.coeFn_smul c ((scale_memLp hκ (Lp.memLp f)).toLp (fun x => f (diagonalScale κ x))),
      MemLp.coeFn_toLp (scale_memLp hκ (Lp.memLp f)),
      (scale_quasi κ hκ).ae (Lp.coeFn_smul c f)] with x h₁ h₂ h₃ h₄
    simpa only [Pi.smul_apply, RingHom.id_apply] using
      h₁.trans (h₄.trans ((congrArg (c • ·) h₃).symm.trans h₂.symm))

theorem scaleL2Linear_ae (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (f : EuclideanL2 ι) :
    scaleL2Linear κ hκ f =ᵐ[euclideanLaw ι] fun x => f (diagonalScale κ x) :=
  MemLp.coeFn_toLp (scale_memLp hκ (Lp.memLp f))

def scaleL2Map (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    EuclideanL2 ι →ₗ[ℂ] EuclideanL2 ι :=
  (Real.sqrt (scaleJacobian κ) : ℂ) • scaleL2Linear κ hκ

theorem scaleL2Map_ae (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (f : EuclideanL2 ι) :
    scaleL2Map κ hκ f =ᵐ[euclideanLaw ι]
      fun x => (Real.sqrt (scaleJacobian κ) : ℂ) * f (diagonalScale κ x) := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (scaleJacobian κ) : ℂ)
    (scaleL2Linear κ hκ f), scaleL2Linear_ae κ hκ f] with x hx hy
  exact hx.trans (congrArg ((Real.sqrt (scaleJacobian κ) : ℂ) * ·) hy)

theorem l2_norm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner f f)]
  congr 1
  funext x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

theorem scaleL2Map_norm (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (f : EuclideanL2 ι) :
    ‖scaleL2Map κ hκ f‖ = ‖f‖ := by
  have hs : ‖scaleL2Map κ hκ f‖ ^ 2 = ‖f‖ ^ 2 := by
    have hi : (fun x => ‖scaleL2Map κ hκ f x‖ ^ 2) =ᵐ[euclideanLaw ι]
        (fun x => ‖(Real.sqrt (scaleJacobian κ) : ℂ) * f (diagonalScale κ x)‖ ^ 2) := by
      filter_upwards [scaleL2Map_ae κ hκ f] with x hx
      rw [hx]
    rw [l2_norm_sq, integral_congr_ae hi]
    simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (scaleJacobian_pos hκ).le]
    rw [integral_const_mul, scale_integral κ hκ (fun x => ‖f x‖ ^ 2)
      ((Lp.memLp f).integrable_norm_pow (by norm_num)), smul_eq_mul,
      mul_inv_cancel_left₀ (scaleJacobian_pos hκ).ne', ← l2_norm_sq]
  nlinarith [norm_nonneg (scaleL2Map κ hκ f), norm_nonneg f]

def scaleL2Isometry (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    EuclideanL2 ι →ₗᵢ[ℂ] EuclideanL2 ι where
  toLinearMap := scaleL2Map κ hκ
  norm_map' := scaleL2Map_norm κ hκ

theorem scaleL2_surjective (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    Function.Surjective (scaleL2Isometry κ hκ) := by
  intro g
  let c : ℂ := (Real.sqrt (scaleJacobian κ) : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Real.sqrt_pos.2 (scaleJacobian_pos hκ)).ne'
  let f := ((inverseScale_memLp hκ (Lp.memLp g)).const_smul c⁻¹).toLp
    (fun x => c⁻¹ * g ((scaleEquiv κ hκ).symm x))
  refine ⟨f, Lp.ext ?_⟩
  filter_upwards [scaleL2Map_ae κ hκ f,
    (scale_quasi κ hκ).ae (MemLp.coeFn_toLp
      ((inverseScale_memLp hκ (Lp.memLp g)).const_smul c⁻¹))] with x hx hf
  change scaleL2Map κ hκ f x = g x
  change f (diagonalScale κ x) = c⁻¹ * g ((scaleEquiv κ hκ).symm (diagonalScale κ x)) at hf
  rw [hx, hf]
  change c * (c⁻¹ * g ((scaleEquiv κ hκ).symm (scaleEquiv κ hκ x))) = g x
  rw [(scaleEquiv κ hκ).symm_apply_apply, mul_inv_cancel_left₀ hc]

def scaleUnitary (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) :
    EuclideanL2 ι ≃ₗᵢ[ℂ] EuclideanL2 ι :=
  LinearIsometryEquiv.ofSurjective (scaleL2Isometry κ hκ) (scaleL2_surjective κ hκ)

theorem scaleUnitary_ae (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (f : EuclideanL2 ι) :
    scaleUnitary κ hκ f =ᵐ[euclideanLaw ι]
      fun x => (Real.sqrt (scaleJacobian κ) : ℂ) * f (diagonalScale κ x) :=
  scaleL2Map_ae κ hκ f

end SFLean.Full.W.HFKA04
