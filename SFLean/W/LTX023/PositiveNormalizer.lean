module

public import SFLean.Full.Torus.Exposure

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LTX023

open SFLean.Full.Torus

/-- The test identity determines the exposed marginal as the normalizer density. -/
lemma exposedLaw_eq_withDensity (p : SlabParams)
    (hex : Measurable (expose p)) (hXi : Measurable (Xi p))
    (hfac : Factorization p) :
    ∃ νref : Measure (Exposed p), exposedLaw p = νref.withDensity (Xi p) := by
  obtain ⟨νref, hνref⟩ := hfac
  refine ⟨νref, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [exposedLaw, lintegral_map hf hex,
    lintegral_withDensity_eq_lintegral_mul νref hXi hf]
  simpa only [lintegral_const, Xi, Pi.mul_apply, mul_comm] using
    hνref (fun w => f w.1) (hf.comp measurable_fst)

/-- A measurable normalizer is positive under the marginal it defines. -/
lemma normalizer_positive_ae (p : SlabParams)
    (hex : Measurable (expose p)) (hXi : Measurable (Xi p))
    (hfac : Factorization p) : ∀ᵐ E ∂exposedLaw p, 0 < Xi p E := by
  obtain ⟨νref, hνref⟩ := exposedLaw_eq_withDensity p hex hXi hfac
  rw [hνref, ae_withDensity_iff hXi]
  exact Filter.Eventually.of_forall fun E hE => pos_iff_ne_zero.mpr hE

/-- Finiteness on attained data transfers from selected samples to their marginal. -/
lemma normalizer_finite_ae (p : SlabParams)
    (hex : Measurable (expose p)) (hXi : Measurable (Xi p))
    (hselected : ∀ᵐ z ∂markedSlab p, selected p z)
    (hfinite : ∀ E, attained p E → Xi p E < ⊤) :
    ∀ᵐ E ∂exposedLaw p, Xi p E < ⊤ := by
  rw [exposedLaw, ae_map_iff hex.aemeasurable (measurableSet_lt hXi measurable_const)]
  filter_upwards [hselected] with z hz
  exact hfinite _ ⟨z, hz, rfl⟩

/-- Proposition 9.5: the normalizer is positive and finite under its actual marginal. -/
theorem PositiveNormalizerStatement_holds :
    SFLean.Full.Torus.PositiveNormalizerStatement := by
  intro hp hb hx hk hfinite hfac p hs
  have hex : Measurable (expose p) := (hx p hs).1
  have hXi : Measurable (Xi p) := hk hb hx p hs univ MeasurableSet.univ
  exact (normalizer_positive_ae p hex hXi (hfac p hs)).and
    (normalizer_finite_ae p hex hXi (hp p hs).2.2 (hfinite p hs))

end SFLean.Full.W.LTX023
