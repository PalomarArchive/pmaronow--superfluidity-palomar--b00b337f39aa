module

public import SFLean.W.ACAL37.Companion
public import SFLean.W.ACAL37.Close
public import SFLean.W.RESID209.Correction
public import SFLean.Full.Contrib.RESID05.Columns

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID3

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL37 SFLean.Full.W.ACAL37

theorem companion_state_of_GibbsRootJetSummabilityStatement
    (hcov : CovarianceKernelStatement)
    (hs : SFLean.Full.Contrib.RESID05.GibbsRootJetSummabilityStatement)
    (p : Parameters) (d : ThermalData p.geometry) (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (G : Config p.N → ℝ) (hG : multiplierValid p.geometry p.N G) :
    ∃ τ : State p.geometry p.N,
      stateValid (radius p) univ τ ∧ companionRelation p d G τ := by
  let γ := gibbs p d p.N (fun _ => 0)
  let μ := configLaw p.geometry p.N
  have : SigmaFinite μ := SFLean.Full.W.THW008.configLaw_sigmaFinite _ _
  have hγ := (gibbs_zero_valid p d hd).2.1
  obtain ⟨v, hv, hform, heq, hnorm⟩ := SFLean.Full.W.RESID209.HalfKernelSectionsStatementV3_holds
    p.geometry p.N (radius p) γ hγ
    (gibbs_zero_valid p d hd).2.2.1 (hs p d hp hd)
  let M := tiltMoment p d G
  let q : Config p.N → ℂ := fun Z =>
    (Real.sqrt M⁻¹ : ℂ) * (Real.exp (G Z) : ℂ)
  let V : Config p.N → Jet p.geometry p.N := fun Z => q Z • v Z
  have hM : 0 < M := (tilt_moment_integrable_pos p d hd G hG).2
  have hV : MemLp V 2 μ :=
    ((SFLean.Full.W.THW076.exp_memLp_top hG).const_mul (Real.sqrt M⁻¹ : ℂ)).smul hv
  have hVform : ∀ᵐ Z ∂μ, V Z ∈ formDomain p.geometry (radius p) p.N univ true :=
    hform.mono (fun Z hZ =>
      (SFLean.Full.W.THW019.formSubmodule _ _ _ _ _).smul_mem (q Z) hZ)
  have hVmass : (∫ Z, ‖(V Z).1‖ ^ 2 ∂μ) = 1 := by
    have hpoint (Z : Config p.N) : ‖(V Z).1‖ ^ 2 =
        M⁻¹ * (Real.exp (2 * G Z) * ‖(v Z).1‖ ^ 2) := by
      simp only [V, Prod.smul_fst, norm_smul, q, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (inv_nonneg.mpr hM.le), ← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      ring
    simp_rw [hpoint]
    rw [integral_const_mul, hnorm (fun Z => Real.exp (2 * G Z))
      ((measurable_const.mul (multiplier_measurable hG)).exp) (exp_double_bounded hG)]
    change M⁻¹ * M = 1
    exact inv_mul_cancel₀ hM.ne'
  obtain ⟨τ, hτ, hpair⟩ := SFLean.Full.W.THX006.covariance_form_state hV hVform hVmass
  let F : Config p.N → Config p.N → ℂ := fun Z X => q Z * halfKernel γ X Z
  have hF : StronglyMeasurable (Function.uncurry F) :=
    (((measurable_const.mul (multiplier_measurable hG).exp.complex_ofReal).comp
      measurable_fst).mul ((halfKernel_measurable γ).comp measurable_swap)).stronglyMeasurable
  have hcoe : ∀ᵐ Z ∂μ, (V Z).1 =ᵐ[μ] F Z := by
    filter_upwards [heq] with Z hZ
    filter_upwards [Lp.coeFn_smul (q Z) (v Z).1, hZ] with X hs hk
    change ((q Z) • (v Z).1) X = _
    rw [hs]
    change q Z * (v Z).1 X = _
    rw [hk]
  have hK := hcov (Config p.N) μ inferInstance p.geometry p.N (radius p) V F
    hV hF hcoe τ hτ hpair
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hK] with X hX
  filter_upwards [hX] with Y hY
  let H : Config p.N → ℂ := fun Z => halfKernel γ X Z *
    (Real.exp (2 * G Z) : ℂ) * halfKernel γ Z Y
  have hterm (Z : Config p.N) : F Z X * star (F Z Y) = (M : ℂ)⁻¹ * H Z := by
    simp only [F, star_mul, halfKernel_star, q, star_mul, star_real_complex]
    calc
      _ = (Real.sqrt M⁻¹ : ℂ) ^ 2 * (Real.exp (G Z) : ℂ) ^ 2 *
        (halfKernel γ X Z * halfKernel γ Z Y) := by ring
      _ = _ := by
        rw [real_sqrt_sq_complex _ (inv_nonneg.mpr hM.le), Complex.ofReal_inv,
          ← Complex.ofReal_pow, ← Real.exp_nat_mul]
        dsimp only [H]
        simp only [Nat.cast_ofNat]
        ring
  have hscaled : Integrable (fun Z => (M : ℂ)⁻¹ * H Z) μ := by
    simpa only [hterm] using hY.1
  have hH : Integrable H μ := by
    have h := hscaled.const_mul (M : ℂ)
    simpa only [← mul_assoc, mul_inv_cancel₀ hMc, one_mul] using h
  refine ⟨hH, ?_⟩
  rw [hY.2]
  simp_rw [hterm]
  rw [integral_const_mul]
  change (M : ℂ)⁻¹ * (∫ Z, H Z ∂μ) = (∫ Z, H Z ∂μ) / (M : ℂ)
  ring

theorem TiltStatesStatement_of_GibbsRootJetSummabilityStatement
    (hcov : CovarianceKernelStatement)
    (hs : SFLean.Full.Contrib.RESID05.GibbsRootJetSummabilityStatement) :
    SFLean.Full.Contrib.ACAL.TiltStatesStatement := by
  intro hmul p d hp hd _hhalf G hG
  obtain ⟨σ, hσ, ht⟩ := tilted_state_of_covariance_kernel hcov hmul p d hp hd G hG
  obtain ⟨τ, hτ, hc⟩ :=
    companion_state_of_GibbsRootJetSummabilityStatement hcov hs p d hp hd G hG
  obtain ⟨hi, hpos⟩ := tilt_moment_integrable_pos p d hd G hG
  exact ⟨hi, hpos, σ, τ, hσ, hτ, ht, hc⟩

end SFLean.Full.W.RESID3
