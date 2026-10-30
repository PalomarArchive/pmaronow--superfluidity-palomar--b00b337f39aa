module

public import SFLean.W.RESID326.Projection

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID326
open SFLean.Full.Thermal.Energy

theorem split_product_integrable {g : Geometry} {h : HeatKernelData g}
    {r t : ℝ} {j : ℕ} {W : Point → ℝ} (X : Config j)
    (π : Equiv.Perm (Fin j)) (f : Scalar g j)
    (hf : (f : Config j → ℂ) =ᵐ[configLaw g j]
      fun Y => (h.labelled r j W (t/2) X Y : ℂ))
    (hc : (fun Z => (h.labelled r j W (t/2) Z (fun i => X (π i)) : ℂ))
      =ᵐ[configLaw g j] (THW079.permutationCLM g π⁻¹ f : Config j → ℂ)) :
    Integrable (fun Z => h.labelled r j W (t/2) X Z *
      h.labelled r j W (t/2) Z (fun i => X (π i))) (configLaw g j) := by
  apply (L2.integrable_inner (𝕜 := ℂ) f (THW079.permutationCLM g π⁻¹ f)).re.congr
  filter_upwards [hf, hc] with Z hZ hcZ
  rw [hZ, ← hcZ]
  simp [RCLike.inner_apply, mul_comm]

theorem splitKernel_eq_inner {g : Geometry} {h : HeatKernelData g}
    {r t : ℝ} {j : ℕ} {W : Point → ℝ} (X : Config j)
    (π : Equiv.Perm (Fin j)) (f : Scalar g j)
    (hf : (f : Config j → ℂ) =ᵐ[configLaw g j]
      fun Y => (h.labelled r j W (t/2) X Y : ℂ))
    (hc : (fun Z => (h.labelled r j W (t/2) Z (fun i => X (π i)) : ℂ))
      =ᵐ[configLaw g j] (THW079.permutationCLM g π⁻¹ f : Config j → ℂ)) :
    splitKernel g h r j W t X (fun i => X (π i)) =
      (inner ℂ f (THW079.permutationCLM g π⁻¹ f)).re := by
  have hi : (∫ Z, inner ℂ (f Z) (THW079.permutationCLM g π⁻¹ f Z)
      ∂configLaw g j).re =
      ∫ Z, (inner ℂ (f Z) (THW079.permutationCLM g π⁻¹ f Z)).re ∂configLaw g j := by
    simpa using (integral_re
      (L2.integrable_inner (𝕜 := ℂ) f (THW079.permutationCLM g π⁻¹ f))).symm
  rw [L2.inner_def, hi]
  apply integral_congr_ae
  filter_upwards [hf, hc] with Z hZ hcZ
  rw [hZ, ← hcZ]
  simp [RCLike.inner_apply, mul_comm]

theorem averagedSplit_eq_norm {g : Geometry} {h : HeatKernelData g}
    {r t : ℝ} {j : ℕ} {W : Point → ℝ} (X : Config j) (f : Scalar g j)
    (hf : (f : Config j → ℂ) =ᵐ[configLaw g j]
      fun Y => (h.labelled r j W (t/2) X Y : ℂ))
    (hc : ∀ π : Equiv.Perm (Fin j),
      (fun Z => (h.labelled r j W (t/2) Z (fun i => X (π i)) : ℂ))
        =ᵐ[configLaw g j] (THW079.permutationCLM g π⁻¹ f : Config j → ℂ)) :
    (j.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin j),
      splitKernel g h r j W t X (fun i => X (π i)) = ‖boseProjection g j f‖ ^ 2 := by
  rw [← boseProjection_norm_sq, boseProjection_apply, inner_smul_right, inner_sum]
  have hs : ∑ π : Equiv.Perm (Fin j), inner ℂ f (THW079.permutationCLM g π⁻¹ f) =
      ∑ π : Equiv.Perm (Fin j), inner ℂ f (THW079.permutationCLM g π f) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin j)))
      (fun π => inner ℂ f (THW079.permutationCLM g π f))
  rw [← hs]
  simp_rw [splitKernel_eq_inner X _ f hf (hc _)]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

theorem boseSquare_eq_norm {g : Geometry} {h : HeatKernelData g}
    {r t : ℝ} {j : ℕ} {W : Point → ℝ} (X : Config j) (f : Scalar g j)
    (hf : (f : Config j → ℂ) =ᵐ[configLaw g j]
      fun Y => (h.labelled r j W t X Y : ℂ)) :
    (∫⁻ Y, ENNReal.ofReal (‖Contrib.RESID221.boseKernel g h r j W t X Y‖ ^ 2)
      ∂configLaw g j) = ENNReal.ofReal (‖boseProjection g j f‖ ^ 2) := by
  calc
    _ = ∫⁻ Y, ENNReal.ofReal (‖boseProjection g j f Y‖ ^ 2) ∂configLaw g j := by
      apply lintegral_congr_ae
      filter_upwards [boseProjection_row X f hf] with Y hY
      rw [hY]
    _ = _ := by
      rw [Contrib.CC01.HalfTrace.integral_sq_norm _ (Lp.memLp _), Lp.toLp_coeFn]

theorem permutation_half_square_of_row {g : Geometry} {h : HeatKernelData g}
    {r t : ℝ} {j : ℕ} {W : Point → ℝ} (X : Config j) (f : Scalar g j)
    (hf : (f : Config j → ℂ) =ᵐ[configLaw g j]
      fun Y => (h.labelled r j W (t/2) X Y : ℂ))
    (hc : ∀ π : Equiv.Perm (Fin j),
      (fun Z => (h.labelled r j W (t/2) Z (fun i => X (π i)) : ℂ))
        =ᵐ[configLaw g j] (THW079.permutationCLM g π⁻¹ f : Config j → ℂ))
    (hp : ∀ Y Z, 0 ≤ h.labelled r j W (t/2) Y Z) :
    (∀ π : Equiv.Perm (Fin j), Integrable
      (fun Z => h.labelled r j W (t/2) X Z *
        h.labelled r j W (t/2) Z (fun i => X (π i))) (configLaw g j)) ∧
    ENNReal.ofReal ((j.factorial : ℝ)⁻¹) *
      ∑ π : Equiv.Perm (Fin j), ENNReal.ofReal
        (splitKernel g h r j W t X (fun i => X (π i))) =
      ∫⁻ Y, ENNReal.ofReal (‖Contrib.RESID221.boseKernel g h r j W (t/2) X Y‖ ^ 2)
        ∂configLaw g j := by
  refine ⟨fun π => split_product_integrable X π f hf (hc π), ?_⟩
  have hn (π : Equiv.Perm (Fin j)) :
      0 ≤ splitKernel g h r j W t X (fun i => X (π i)) :=
    integral_nonneg (fun Z => mul_nonneg (hp X Z) (hp Z _))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ => hn π),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    averagedSplit_eq_norm X f hf hc, boseSquare_eq_norm X f hf]

end SFLean.Full.W.RESID326
