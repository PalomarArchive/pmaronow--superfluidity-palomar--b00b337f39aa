module

public import SFLean.W.RESID222.Projection
public import SFLean.Full.Contrib.RESID222.HalfRows

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID222
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID222

theorem oldProjection_row {p : Parameters} {h : HeatKernelData p.geometry}
    {n : ℕ} {W : Point → ℝ} (X : Config (n+1)) (f : Scalar p.geometry (n+1))
    (hf : (f : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
      fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ)) :
    (oldProjection p.geometry n f : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
      oldLabelHalfKernel p h n W X := by
  have hπ (π : Equiv.Perm (Fin n)) :=
    (THW079.permuteConfig_preserving p.geometry (ARM.fixZero n π)).quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [oldProjection_ae p.geometry n f, ae_all_iff.mpr hπ] with Y hY hperm
  rw [hY]
  simp only [oldLabelHalfKernel, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => hperm π)

theorem splitKernel_eq_row_inner {p : Parameters} {h : HeatKernelData p.geometry}
    {n : ℕ} {W : Point → ℝ} (X : Config (n+1)) (π : Equiv.Perm (Fin n))
    (f : Scalar p.geometry (n+1))
    (hf : (f : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
      fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ))
    (hc : (fun Z => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) Z
      (oldConfig π X) : ℂ)) =ᵐ[configLaw p.geometry (n+1)]
      (oldPullback p.geometry π⁻¹ f : Config (n+1) → ℂ)) :
    splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X) =
      (inner ℂ f (oldPullback p.geometry π⁻¹ f)).re := by
  have hi : (∫ Z, inner ℂ (f Z) (oldPullback p.geometry π⁻¹ f Z)
      ∂configLaw p.geometry (n+1)).re =
      ∫ Z, (inner ℂ (f Z) (oldPullback p.geometry π⁻¹ f Z)).re
        ∂configLaw p.geometry (n+1) := by
    simpa using (integral_re
      (L2.integrable_inner (𝕜 := ℂ) f (oldPullback p.geometry π⁻¹ f))).symm
  rw [L2.inner_def, hi]
  apply integral_congr_ae
  filter_upwards [hf, hc] with Z hZ hcZ
  rw [hZ, ← hcZ]
  simp [RCLike.inner_apply, mul_comm]

theorem oldLabelSplitDiagonal_eq_projection {p : Parameters}
    {h : HeatKernelData p.geometry} {n : ℕ} {W : Point → ℝ}
    (X : Config (n+1)) (f : Scalar p.geometry (n+1))
    (hf : (f : Config (n+1) → ℂ) =ᵐ[configLaw p.geometry (n+1)]
      fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ))
    (hc : ∀ π : Equiv.Perm (Fin n),
      (fun Z => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) Z
        (oldConfig π X) : ℂ)) =ᵐ[configLaw p.geometry (n+1)]
        (oldPullback p.geometry π⁻¹ f : Config (n+1) → ℂ)) :
    oldLabelSplitDiagonal p h n W X = ‖oldProjection p.geometry n f‖ ^ 2 := by
  rw [← oldProjection_norm_sq, oldProjection_apply, inner_smul_right, inner_sum]
  have hs : ∑ π : Equiv.Perm (Fin n), inner ℂ f (oldPullback p.geometry π⁻¹ f) =
      ∑ π : Equiv.Perm (Fin n), inner ℂ f (oldPullback p.geometry π f) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun π => inner ℂ f (oldPullback p.geometry π f))
  rw [← hs]
  change (n.factorial : ℝ)⁻¹ * (∑ π : Equiv.Perm (Fin n),
    splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X)) = _
  simp_rw [splitKernel_eq_row_inner X _ f hf (hc _)]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

theorem DistinguishedHalfConvolutionStatement_of_labelled_rows
    (hr : LabelledHalfRowsStatement) : DistinguishedHalfConvolutionStatement := by
  intro htr p hp h hres hpos n hn W hW R hR
  obtain ⟨K, hK, hcol⟩ := hr htr p hp h hres hpos n hn W hW
  filter_upwards [hK, ae_all_iff.mpr hcol, hR] with X hX hcols hRX
  have heq : R X = oldProjection p.geometry n (K X) :=
    Lp.ext (hRX.trans (oldProjection_row X (K X) hX).symm)
  rw [heq]
  exact oldLabelSplitDiagonal_eq_projection X (K X) hX hcols

end SFLean.Full.W.RESID222
