module

public import SFLean.W.ROUTE.CovarianceKernel
public import SFLean.W.ACAL44.Companion
public import SFLean.W.RESID.ConsumerAdapters
public import SFLean.W.RESID317.Smoothing
public import SFLean.W.RESID318.Columns
public import SFLean.W.FRONT07S.Representatives
public import SFLean.W.FRONT201S.FastSeries
public import SFLean.W.RESID408S.Equivalence

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace SFLean.Full.W.ROUTE

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.RESID05

theorem HalfKernelColumnsStatementV3_holds : HalfKernelColumnsStatementV3 :=
  RESID05.HalfKernelColumnsStatementV3_of_summability
    RESID317.GibbsRootJetSummabilityStatement_holds

theorem companionRelation_of_kernel (p : Parameters) (d : ThermalData p.geometry)
    (F : Config p.N → ℝ) (hpos : 0 < tiltMoment p d F) (τ : State p.geometry p.N)
    (hkernel : ∀ᵐ X ∂configLaw p.geometry p.N, ∀ᵐ Y ∂configLaw p.geometry p.N,
      Integrable (fun Z => normalizedKernel p d F hpos (Z, X) *
        star (normalizedKernel p d F hpos (Z, Y))) (configLaw p.geometry p.N) ∧
      stateKernel τ X Y = ∫ Z, normalizedKernel p d F hpos (Z, X) *
        star (normalizedKernel p d F hpos (Z, Y)) ∂configLaw p.geometry p.N) :
    companionRelation p d F τ := by
  have hne : (tiltMoment p d F : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  filter_upwards [hkernel] with X hX
  filter_upwards [hX] with Y hXY
  have heq : (fun Z => normalizedKernel p d F hpos (Z, X) *
      star (normalizedKernel p d F hpos (Z, Y))) =
      (fun Z => (halfKernel (gibbs p d p.N (fun _ => 0)) X Z *
        (Real.exp (2 * F Z) : ℂ) * halfKernel (gibbs p d p.N (fun _ => 0)) Z Y) /
        (tiltMoment p d F : ℂ)) := by
    funext Z
    dsimp only [normalizedKernel]
    rw [ACAL44.normalized_product _ _ hpos, ACAL44.halfKernel_star]
  have hscale : (fun Z => (tiltMoment p d F : ℂ) *
      (normalizedKernel p d F hpos (Z, X) *
        star (normalizedKernel p d F hpos (Z, Y)))) =
      (fun Z => halfKernel (gibbs p d p.N (fun _ => 0)) X Z *
        (Real.exp (2 * F Z) : ℂ) * halfKernel (gibbs p d p.N (fun _ => 0)) Z Y) := by
    funext Z
    rw [congrFun heq Z]
    field_simp
  refine ⟨?_, ?_⟩
  · exact hscale ▸ (hXY.1.const_mul (tiltMoment p d F : ℂ))
  · rw [hXY.2, heq, integral_div]

theorem simple_companion_state_of_V3
    (hcolumns : HalfKernelColumnsStatementV3)
    (hkinetic : SFLean.Full.Contrib.ACAL44.CovarianceKineticStatement)
    (hkernel : SFLean.Full.Contrib.ROUTE.CovarianceKernelStatementV3)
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
  refine ⟨τ, hτ, hk, ACAL44.finiteEntropy_of_finiteKinetic he p.geometry hp.1
    (radius p) p.N τ hτ hk, ?_⟩
  exact companionRelation_of_kernel p d F hpos τ
    (hkernel p.geometry (radius p) p.N v hv (normalizedKernel p d F hpos)
      hmeas.aestronglyMeasurable hcol τ hτ hpair)

theorem CompanionSimpleStatesStatement_of_V3
    (hcolumns : HalfKernelColumnsStatementV3)
    (hkinetic : SFLean.Full.Contrib.ACAL44.CovarianceKineticStatement)
    (hkernel : SFLean.Full.Contrib.ROUTE.CovarianceKernelStatementV3) :
    SFLean.Full.Contrib.ACAL.CompanionSimpleStatesStatement := by
  intro he p d hp hd hhalf G hG hpos τ _ _ _ _
  obtain ⟨F, hbound, hFn, hlim, hcost⟩ :=
    ACAL44.symmetric_classical_tilt_simple_approximation p d G hG hpos
  have hstates (n : ℕ) : ∃ τn : State p.geometry p.N,
      stateValid (radius p) univ τn ∧ finiteKinetic τn ∧ finiteEntropy τn ∧
      companionRelation p d (F n) τn :=
    simple_companion_state_of_V3 hcolumns hkinetic hkernel he p d hp hd hhalf
      (F n) (F n).measurable (hFn n).1 (F n).finite_range
      (by obtain ⟨M, hM⟩ := hbound; exact ⟨M, hM n⟩) (hFn n).2.1 (hFn n).2.2.2
  choose τseq hvalid hkin hent hcomp using hstates
  refine ⟨fun n => F n, τseq, hbound, ?_, hlim, hcost⟩
  intro n
  exact ⟨(F n).measurable, (hFn n).1, (F n).finite_range, (hFn n).2.1,
    (hFn n).2.2.1, (hFn n).2.2.2, hvalid n, hkin n, hent n, hcomp n⟩

theorem CompanionSimpleStatesStatement_holds :
    SFLean.Full.Contrib.ACAL.CompanionSimpleStatesStatement :=
  CompanionSimpleStatesStatement_of_V3 HalfKernelColumnsStatementV3_holds
    RESID.CovarianceKineticStatement_holds CovarianceKernelStatementV3_holds

end SFLean.Full.W.ROUTE
