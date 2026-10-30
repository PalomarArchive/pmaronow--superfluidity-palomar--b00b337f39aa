module

public import SFLean.W.UFK28S.PeriodicLaplacian
public import SFLean.W.UFK28O.Taylor

@[expose] public section

/-! Uniform bounds for smooth periodic lifts and the pointwise form of the anisotropic
negative Laplacian of UFK28S. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK28O

open Operators Contrib.BHYP

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

theorem representative_mem_box (x : Periodic ι L) :
    periodicRepresentative ι L x ∈ Set.univ.pi (fun _ : ι => Icc (0 : ℝ) L.val) := by
  intro i _
  have h := (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (x i)).property
  change (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (x i)).val ∈ Icc (0 : ℝ) L.val
  exact ⟨h.1, by linarith [h.2]⟩

theorem lift_second_translate (f : Periodic ι L → ℂ) (y : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun z => f (periodicProject ι L z))) y =
      fderiv ℝ (fderiv ℝ (fun z => f (periodicProject ι L z)))
        (periodicRepresentative ι L (periodicProject ι L y)) := by
  set r := periodicRepresentative ι L (periodicProject ι L y)
  have ha : periodicProject ι L (y - r) = 0 := by
    rw [UFK29.periodicProject_sub, UFK29.periodicProject_representative, sub_self]
  have hfun : (fun z => fderiv ℝ (fun z => f (periodicProject ι L z)) (z + (y - r))) =
      fderiv ℝ (fun z => f (periodicProject ι L z)) := by
    funext z
    apply UFK29.liftFDeriv_eq
    rw [UFK29.periodicProject_add, ha, add_zero]
  have h := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fderiv ℝ (fun z => f (periodicProject ι L z))) (x := r) (y - r)
  rw [hfun, show r + (y - r) = y by abel] at h
  exact h.symm

theorem lift_bound {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) :
    ∃ B : ℝ, ∀ y, ‖f (periodicProject ι L y)‖ ≤ B := by
  have : Fact (0 < L.val) := ⟨L.property⟩
  have hc := UFK28S.periodic_smooth_continuous ι L hf
  obtain ⟨B, hB⟩ := (isCompact_range hc).isBounded.exists_norm_le
  exact ⟨B, fun y => hB _ ⟨_, rfl⟩⟩

theorem periodic_bound {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) :
    ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B := by
  have : Fact (0 < L.val) := ⟨L.property⟩
  have hc := UFK28S.periodic_smooth_continuous ι L hf
  obtain ⟨B, hB⟩ := (isCompact_range hc).isBounded.exists_norm_le
  exact ⟨B, fun y => hB _ ⟨_, rfl⟩⟩

theorem lift_second_bound {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      ‖fderiv ℝ (fderiv ℝ (fun z => f (periodicProject ι L z))) y‖ ≤ C := by
  have hcn : Continuous (fun y => ‖fderiv ℝ (fderiv ℝ (fun z => f (periodicProject ι L z))) y‖) :=
    ((hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous.norm
  obtain ⟨C, hC⟩ := (isCompact_univ_pi (fun _ : ι => isCompact_Icc (a := (0 : ℝ))
    (b := L.val))).exists_bound_of_continuousOn hcn.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  rw [lift_second_translate]
  have h := hC _ (representative_mem_box ι L (periodicProject ι L y))
  rw [Real.norm_eq_abs] at h
  exact ((le_abs_self _).trans h).trans (le_max_left _ _)

theorem periodicDerivative_twice {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) (i : ι) (x : Periodic ι L) :
    periodicDerivative ι L (periodicDerivative ι L f i) i x =
      hess (fun z => f (periodicProject ι L z)) (periodicRepresentative ι L x)
        (Pi.single i 1) := by
  have he : (fun y => periodicDerivative ι L f i (periodicProject ι L y)) =
      fun y => fderiv ℝ (fun z => f (periodicProject ι L z)) y (Pi.single i 1) :=
    funext (UFK28S.periodicDerivative_project ι L f i)
  change fderiv ℝ (fun y => periodicDerivative ι L f i (periodicProject ι L y))
    (periodicRepresentative ι L x) (Pi.single i 1) = _
  rw [he]
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have h := ((hd.differentiable (by simp) (periodicRepresentative ι L x)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single i (1 : ℝ) : ι → ℝ) (periodicRepresentative ι L x))).fderiv
  have h2 := congrArg (fun A : (ι → ℝ) →L[ℝ] ℂ => A (Pi.single i 1)) h
  simpa [hess] using h2

/-- The pointwise anisotropic negative Laplacian of a smooth periodic function. -/
def lapFun (κ : ι → ℝ) (f : Periodic ι L → ℂ) (x : Periodic ι L) : ℂ :=
  -∑ i, (κ i : ℂ) * hess (fun z => f (periodicProject ι L z)) (periodicRepresentative ι L x)
    (Pi.single i 1)

theorem laplacianLp_ae (κ : ι → ℝ) {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) :
    (UFK28S.laplacianLp ι L κ f hf : Periodic ι L → ℂ) =ᵐ[periodicLaw ι L]
      lapFun ι L κ f := by
  unfold UFK28S.laplacianLp UFK28S.derivativeLp
  have hs (i : ι) := Lp.coeFn_smul (κ i : ℂ)
    ((UFK28S.periodic_smooth_memLp ι L (UFK28S.periodicDerivative_smooth ι L
      (UFK28S.periodicDerivative_smooth ι L hf i) i)).toLp
        (periodicDerivative ι L (periodicDerivative ι L f i) i))
  have ht (i : ι) := (UFK28S.periodic_smooth_memLp ι L (UFK28S.periodicDerivative_smooth ι L
      (UFK28S.periodicDerivative_smooth ι L hf i) i)).coeFn_toLp
  filter_upwards [Lp.coeFn_neg (∑ i, (κ i : ℂ) •
      (UFK28S.periodic_smooth_memLp ι L (UFK28S.periodicDerivative_smooth ι L
        (UFK28S.periodicDerivative_smooth ι L hf i) i)).toLp
          (periodicDerivative ι L (periodicDerivative ι L f i) i)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => (κ i : ℂ) •
      (UFK28S.periodic_smooth_memLp ι L (UFK28S.periodicDerivative_smooth ι L
        (UFK28S.periodicDerivative_smooth ι L hf i) i)).toLp
          (periodicDerivative ι L (periodicDerivative ι L f i) i)),
    ae_all_iff.mpr hs, ae_all_iff.mpr ht] with x h1 h2 h3 h4
  rw [h1, Pi.neg_apply, h2, lapFun]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h3 i, Pi.smul_apply, h4 i, smul_eq_mul, periodicDerivative_twice ι L hf i x]

theorem lapFun_bound (κ : ι → ℝ) {f : Periodic ι L → ℂ}
    (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z))) :
    ∃ A : ℝ, ∀ x, ‖lapFun ι L κ f x‖ ≤ A := by
  obtain ⟨C, _, hC⟩ := lift_second_bound ι L hf
  refine ⟨∑ i, ‖(κ i : ℂ)‖ * (C * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ *
    ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖), fun x => ?_⟩
  rw [lapFun, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  gcongr
  unfold hess
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  gcongr
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

end SFLean.Full.W.UFK28O
