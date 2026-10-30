module

public import SFLean.W.ACAL44.Classical
public import SFLean.W.ACAL44.Entropy
public import SFLean.Full.Contrib.ACAL44.Residuals
public import SFLean.W.THX006.FormSpectralization

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.ACAL44

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL44

theorem halfKernel_star {g : Geometry} {j : ℕ} (ρ : State g j) (X Y : Config j) :
    star (halfKernel ρ X Y) = halfKernel ρ Y X := by
  rw [halfKernel, tsum_star, halfKernel]
  apply tsum_congr
  intro k
  have hreal (a : ℝ) : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  simp only [star_mul, star_star, hreal]
  ring

theorem normalized_product (f M : ℝ) (hM : 0 < M) (a b : ℂ) :
    ((Real.exp f : ℂ) * a / (Real.sqrt M : ℂ)) *
      star ((Real.exp f : ℂ) * b / (Real.sqrt M : ℂ)) =
      a * (Real.exp (2 * f) : ℂ) * star b / (M : ℂ) := by
  have hs : (Real.sqrt M : ℂ) ^ 2 = (M : ℂ) := by
    exact_mod_cast Real.sq_sqrt hM.le
  have hsq : (Real.sqrt M : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hM).ne'
  simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [two_mul, Real.exp_add, Complex.ofReal_mul, ← hs]
  field_simp

theorem companionRelation_of_columns (p : Parameters) (d : ThermalData p.geometry)
    (F : Config p.N → ℝ) (hpos : 0 < tiltMoment p d F)
    (v : Config p.N → Jet p.geometry p.N) (τ : State p.geometry p.N)
    (hcol : ∀ᵐ X ∂configLaw p.geometry p.N, ∀ᵐ Z ∂configLaw p.geometry p.N,
      (v Z).1 X = (Real.exp (F Z) : ℂ) *
        halfKernel (gibbs p d p.N (fun _ => 0)) X Z /
        (Real.sqrt (tiltMoment p d F) : ℂ))
    (hkernel : ∀ᵐ X ∂configLaw p.geometry p.N, ∀ᵐ Y ∂configLaw p.geometry p.N,
      Integrable (fun Z => (v Z).1 X * star ((v Z).1 Y)) (configLaw p.geometry p.N) ∧
      stateKernel τ X Y = ∫ Z, (v Z).1 X * star ((v Z).1 Y)
        ∂configLaw p.geometry p.N) : companionRelation p d F τ := by
  have hne : (tiltMoment p d F : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  filter_upwards [hcol, hkernel] with X hX hkernelX
  filter_upwards [hcol, hkernelX] with Y hY hXY
  have heq : (fun Z => (v Z).1 X * star ((v Z).1 Y)) =ᵐ[configLaw p.geometry p.N]
      (fun Z => (halfKernel (gibbs p d p.N (fun _ => 0)) X Z *
        (Real.exp (2 * F Z) : ℂ) * halfKernel (gibbs p d p.N (fun _ => 0)) Z Y) /
        (tiltMoment p d F : ℂ)) := by
    filter_upwards [hX, hY] with Z hXZ hYZ
    rw [hXZ, hYZ, normalized_product _ _ hpos, halfKernel_star]
  have hscale : (fun Z => (tiltMoment p d F : ℂ) *
      ((v Z).1 X * star ((v Z).1 Y))) =ᵐ[configLaw p.geometry p.N]
      (fun Z => halfKernel (gibbs p d p.N (fun _ => 0)) X Z *
        (Real.exp (2 * F Z) : ℂ) * halfKernel (gibbs p d p.N (fun _ => 0)) Z Y) := by
    filter_upwards [heq] with Z hZ
    rw [hZ]
    field_simp
  refine ⟨(hXY.1.const_mul (tiltMoment p d F : ℂ)).congr hscale, ?_⟩
  rw [hXY.2, integral_congr_ae heq, integral_div]

theorem simple_companion_state_of_residuals
    (hcolumns : HalfKernelColumnsStatement) (hkinetic : CovarianceKineticStatement)
    (hkernel : CovarianceKernelStatement)
    (he : SFLean.Full.Contrib.ACAL.KineticEntropyStatement)
    (p : Parameters) (d : ThermalData p.geometry) (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (hhalf : SFLean.Full.Fix2.THM1.HalfKernelSquareRootStatementV2 p d)
    (F : Config p.N → ℝ) (hF : Measurable F) (hsym : symmetricReal p.N F)
    (hfinite : (range F).Finite) (hbound : ∃ M : ℝ, ∀ X, |F X| ≤ M)
    (hi : Integrable (fun X => Real.exp (2 * F X)) (equilibriumLaw p d))
    (hpos : 0 < tiltMoment p d F) :
    ∃ τ : State p.geometry p.N,
      stateValid (radius p) univ τ ∧ finiteKinetic τ ∧ finiteEntropy τ ∧
      companionRelation p d F τ := by
  obtain ⟨v, hv, hmeas, hform, hmass, hcol⟩ :=
    hcolumns p d hp hd hhalf F hF hsym hfinite hbound hi hpos
  obtain ⟨τ, hτ, hpair⟩ := THX006.covariance_form_state hv hform hmass
  have hk := hkinetic p.geometry hp.1 (radius p) p.N v hv hform τ hτ hpair
  refine ⟨τ, hτ, hk, finiteEntropy_of_finiteKinetic he p.geometry hp.1
    (radius p) p.N τ hτ hk, ?_⟩
  exact companionRelation_of_columns p d F hpos v τ hcol
    (hkernel p.geometry (radius p) p.N v hv hmeas τ hτ hpair)

theorem CompanionSimpleStatesStatement_of_residuals
    (hcolumns : HalfKernelColumnsStatement) (hkinetic : CovarianceKineticStatement)
    (hkernel : CovarianceKernelStatement) :
    SFLean.Full.Contrib.ACAL.CompanionSimpleStatesStatement := by
  intro he p d hp hd hhalf G hG hpos τ _ _ _ _
  obtain ⟨F, hbound, hFn, hlim, hcost⟩ :=
    symmetric_classical_tilt_simple_approximation p d G hG hpos
  have hstates (n : ℕ) : ∃ τn : State p.geometry p.N,
      stateValid (radius p) univ τn ∧ finiteKinetic τn ∧ finiteEntropy τn ∧
      companionRelation p d (F n) τn :=
    simple_companion_state_of_residuals hcolumns hkinetic hkernel he p d hp hd hhalf
      (F n) (F n).measurable (hFn n).1 (F n).finite_range
      (by obtain ⟨M, hM⟩ := hbound; exact ⟨M, hM n⟩) (hFn n).2.1 (hFn n).2.2.2
  choose τseq hvalid hkin hent hcomp using hstates
  refine ⟨fun n => F n, τseq, hbound, ?_, hlim, hcost⟩
  intro n
  exact ⟨(F n).measurable, (hFn n).1, (F n).finite_range, (hFn n).2.1,
    (hFn n).2.2.1, (hFn n).2.2.2, hvalid n, hkin n, hent n, hcomp n⟩

end SFLean.Full.W.ACAL44
