module

public import SFLean.Full.Contrib.ACAL38.TraceBounds
public import SFLean.W.RESID03.CovarianceTrace
public import SFLean.W.RESID03.MultiplierEnsemble

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.RESID03

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem statePair_of_multiplier_kernel {g : Geometry} {j : ℕ} {r : ℝ}
    {ρ σ : State g j} (hρ : stateValid r univ ρ) (hσ : stateValid r univ σ)
    {G : Config j → ℝ} (hG : multiplierValid g j G) {Z : ℝ} (_hZ : 0 < Z)
    (hkernel : ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      stateKernel σ X Y = (Real.exp (G X) : ℂ) * stateKernel ρ X Y *
        (Real.exp (G Y) : ℂ) / (Z : ℂ)) (u w : Scalar g j) :
    statePair σ u w =
      statePair ρ (THW076.expOnScalar hG u) (THW076.expOnScalar hG w) / (Z : ℂ) := by
  have := THX002.configLaw_sigmaFinite g j
  obtain ⟨L, hL⟩ := hG.2.2.1
  have hprod : ∀ᵐ Q ∂(configLaw g j).prod (configLaw g j),
      stateKernel σ Q.1 Q.2 = (Real.exp (G Q.1) : ℂ) * stateKernel ρ Q.1 Q.2 *
        (Real.exp (G Q.2) : ℂ) / (Z : ℂ) := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr hkernel
    exact measurableSet_eq_fun (THX002.stateKernel_measurable σ)
      ((((hL.continuous.measurable.exp.complex_ofReal.comp measurable_fst).mul
        (THX002.stateKernel_measurable ρ)).mul
        (hL.continuous.measurable.exp.complex_ofReal.comp measurable_snd)).div_const _)
  rw [THX002.statePair_kernel_integral (THX006.stateValid_spectral hσ),
    THX002.statePair_kernel_integral (THX006.stateValid_spectral hρ), ← integral_div]
  apply integral_congr_ae
  filter_upwards [hprod,
    Measure.quasiMeasurePreserving_fst.ae (THW076.expOnScalar_coe hG u),
    Measure.quasiMeasurePreserving_snd.ae (THW076.expOnScalar_coe hG w)]
    with Q hQ hu hw
  simp only [hQ, hu, hw, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

theorem MultiplierKernelTraceBoundStatement_holds :
    SFLean.Full.Contrib.ACAL38.MultiplierKernelTraceBoundStatement := by
  intro g hg r j ρ σ hρ hσ G hG hk Z hZ hkernel s
  have hv := multiplierEnsemble_memLp hG hρ hk hZ
  have hform : ∀ᵐ k ∂Measure.count,
      multiplierEnsemble hG ρ hZ k ∈ formDomain g r j univ true :=
    Filter.Eventually.of_forall (multiplierEnsemble_mem_formDomain hG hρ hZ)
  have hpair (u w : Scalar g j) : statePair σ u w =
      ∫ k : ℕ, inner ℂ u (multiplierEnsemble hG ρ hZ k).1 *
        inner ℂ (multiplierEnsemble hG ρ hZ k).1 w ∂Measure.count := by
    rw [multiplierEnsemble_pair hG hρ hk hZ,
      statePair_of_multiplier_kernel hρ hσ hG hZ hkernel]
  simpa only [multiplierEnsemble_integral_kinetic hG hρ hk hZ] using
    covariance_kinetic_sum_le hg hv hform hσ hpair s

end SFLean.Full.W.RESID03
