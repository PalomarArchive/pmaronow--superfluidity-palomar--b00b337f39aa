module

public import SFLean.W.ACAL37.Ensemble
public import SFLean.Full.Contrib.ACAL37.KernelNodes

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL37

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL37

theorem real_sqrt_sq_complex (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]

theorem star_real_complex (x : ℝ) : star (x : ℂ) = (x : ℂ) :=
  Complex.conj_ofReal x

theorem tilted_state_of_covariance_kernel
    (hcov : CovarianceKernelStatement)
    (hmul : SFLean.Full.Contrib.ACAL.MultiplierDomainStatement)
    (p : Parameters) (d : ThermalData p.geometry) (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (G : Config p.N → ℝ) (hG : multiplierValid p.geometry p.N G) :
    ∃ σ : State p.geometry p.N,
      stateValid (radius p) univ σ ∧ tiltRelation p d G σ := by
  obtain ⟨v, hv, _, _, heq, σ, hσ, hpair⟩ :=
    tilted_covariance_state hmul p d hp hd G hG
  let γ := gibbs p d p.N (fun _ => 0)
  let M := tiltMoment p d G
  let F : ℕ → Config p.N → ℂ := fun k X =>
    (Real.sqrt M⁻¹ : ℂ) * (Real.exp (G X) : ℂ) *
      (Real.sqrt (γ.weight k) : ℂ) * (γ.vector k).1 X
  have hF : StronglyMeasurable (Function.uncurry F) := by
    apply SFLean.Full.W.THX006.stronglyMeasurable_countable_family
    intro k
    exact ((stronglyMeasurable_const.mul
      ((multiplier_measurable hG).exp.complex_ofReal.stronglyMeasurable)).mul
      stronglyMeasurable_const).mul (Lp.stronglyMeasurable _)
  have hK := hcov ℕ Measure.count inferInstance p.geometry p.N (radius p) v F hv hF
    (ae_of_all _ heq) σ hσ hpair
  have hw : ∀ k, 0 ≤ γ.weight k := (gibbs_zero_valid p d hd).2.1.1
  have hM : 0 < M := (tilt_moment_integrable_pos p d hd G hG).2
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hK] with X hX
  filter_upwards [hX] with Y hY
  have hterm (k : ℕ) : F k X * star (F k Y) =
      ((Real.exp (G X) : ℂ) * (Real.exp (G Y) : ℂ) / (M : ℂ)) *
        ((γ.weight k : ℂ) * (γ.vector k).1 X * star ((γ.vector k).1 Y)) := by
    simp only [F, star_mul, star_real_complex]
    calc
      _ = (Real.sqrt M⁻¹ : ℂ) ^ 2 *
        ((Real.exp (G X) : ℂ) * (Real.exp (G Y) : ℂ)) *
        (Real.sqrt (γ.weight k) : ℂ) ^ 2 *
        ((γ.vector k).1 X * star ((γ.vector k).1 Y)) := by ring
      _ = _ := by
        rw [real_sqrt_sq_complex _ (inv_nonneg.mpr hM.le),
          real_sqrt_sq_complex _ (hw k), Complex.ofReal_inv]
        simp only [div_eq_mul_inv]
        ring
  change stateKernel σ X Y = _
  rw [hY.2, integral_countable hY.1]
  simp only [count_real_singleton, one_smul]
  simp_rw [hterm]
  rw [tsum_mul_left]
  change _ * stateKernel γ X Y = _
  dsimp only [M, γ]
  ring

end SFLean.Full.W.ACAL37
