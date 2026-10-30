module

public import SFLean.W.AMM18.WeakJets

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.AMM18

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smooth_lift_weak_pairing (ρ : Measure E) [IsAddHaarMeasure ρ]
    (T U : Set E) (hUT : U ⊆ T) (q : E → E) (hq : ∀ x ∈ U, q x = x)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (hμ : μ = ρ.restrict T)
    (f : E → ℂ) (hF : ContDiff ℝ ∞ (f ∘ q))
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (v : E)
    (m0 : MemLp f 2 μ)
    (m1 : MemLp (fun x => fderiv ℝ (f ∘ q) x v) 2 μ) :
    inner ℂ ((real_test_memLp μ φ hφ hc).toLp _) (m1.toLp _) +
      inner ℂ ((real_deriv_memLp μ φ hφ hc v).toLp _) (m0.toLp f) = 0 := by
  subst μ
  rw [real_test_toLp_inner, real_test_toLp_inner]
  have hd : tsupport (fun x => fderiv ℝ φ x v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  have he0 : (∫ x, φ x • fderiv ℝ (f ∘ q) x v ∂ρ.restrict T) =
      ∫ x, φ x • fderiv ℝ (f ∘ q) x v ∂ρ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (hUT (hs h)))
    rw [hφ0, zero_smul]
  have he1 : (∫ x, fderiv ℝ φ x v • f x ∂ρ.restrict T) =
      ∫ x, fderiv ℝ φ x v • (f ∘ q) x ∂ρ := by
    trans ∫ x, fderiv ℝ φ x v • (f ∘ q) x ∂ρ.restrict T
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change fderiv ℝ φ x v • f x = fderiv ℝ φ x v • (f ∘ q) x
        by_cases hx : x ∈ U
        · simp only [Function.comp_apply, hq x hx]
        · have h0 : fderiv ℝ φ x v = 0 := image_eq_zero_of_notMem_tsupport
            (f := fun y => fderiv ℝ φ y v) (x := x)
            (fun h => hx (hd h))
          rw [h0, zero_smul, zero_smul]
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have h0 : fderiv ℝ φ x v = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ φ y v) (x := x)
        (fun h => hx (hUT (hd h)))
      rw [h0, zero_smul]
  rw [he0, he1]
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdF : Continuous (fun x => fderiv ℝ (f ∘ q) x v) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI1 : Integrable (fun x => fderiv ℝ φ x v • (f ∘ q) x) ρ :=
    (hdφ.smul hF.continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).smul_right
  have hI2 : Integrable (fun x => φ x • fderiv ℝ (f ∘ q) x v) ρ :=
    (hφ.continuous.smul hdF).integrable_of_hasCompactSupport hc.smul_right
  have hI0 : Integrable (fun x => φ x • (f ∘ q) x) ρ :=
    (hφ.continuous.smul hF.continuous).integrable_of_hasCompactSupport hc.smul_right
  rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hI1 hI2 hI0
    (fun _ _ => hφ.differentiable (by simp) _) (fun _ _ => hF.differentiable (by simp) _)]
  exact neg_add_cancel _

end SFLean.Full.W.AMM18
