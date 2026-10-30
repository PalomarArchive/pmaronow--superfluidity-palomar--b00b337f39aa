module

public import SFLean.W.F2LTO026.Global

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO026
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def expMeasurableEquiv {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) : Exposed p ≃ᵐ (model A).Exp where
  toEquiv := A.expEquiv
  measurable_toFun := h.2.2.1
  measurable_invFun := h.2.2.2.1

theorem encoding_exposed_law {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) :
    (model A).ν = (exposedLaw p).map A.expEquiv := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hν, _⟩
  exact hν

theorem analytic_laws_of_attained (hm : MassBoundsStatementV2)
    (htables : TableValidityStatement)
    {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (hc : PreparedV2 c) (hp : ScaledInput c p) (h : EncodingAgreementV2 c p A)
    (hcarrier : ∀ᵐ E ∂(model A).ν, attained p (A.expEquiv.symm E)) :
    (model A).AnalyticLaws := by
  refine ⟨mass_parameters hc hp h, comparison_cint h, ball_bound h, ?_⟩
  filter_upwards [hcarrier] with E hE
  have hh := fiber_hypotheses hm htables hc hp h (A.expEquiv.symm E) hE
  exact Eq.mp (congrArg (fun e => SFLean.Surgery.FiberHypotheses
    (model A).geom ((model A).rows e) ((model A).fiber e) (model A).cmp)
    (A.expEquiv.apply_symm_apply E)) hh

theorem analytic_laws_of_exposed_support (hm : MassBoundsStatementV2)
    (htables : TableValidityStatement)
    {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (hc : PreparedV2 c) (hp : ScaledInput c p) (h : EncodingAgreementV2 c p A)
    (hsupport : ∀ᵐ E ∂exposedLaw p, attained p E) :
    (model A).AnalyticLaws := by
  apply analytic_laws_of_attained hm htables hc hp h
  rw [encoding_exposed_law h]
  change ∀ᵐ E ∂(exposedLaw p).map (expMeasurableEquiv h),
    attained p ((expMeasurableEquiv h).symm E)
  exact (expMeasurableEquiv h).measurableEmbedding.ae_map_iff.mpr
    (hsupport.mono fun E hE => by
      simpa only [MeasurableEquiv.symm_apply_apply] using hE)

end SFLean.Full.W.F2LTO026
