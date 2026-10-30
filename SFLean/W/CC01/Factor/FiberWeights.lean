module

public import SFLean.W.CC01.Factor.MatchingSupport
public import SFLean.W.CC01.Factor.Rectangles

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def fiberWeight (p : Parameters) (L : Allocation p) (E : Exposed p) (z : Marked p) : ℝ≥0∞ :=
  if selected p z ∧ expose p z = E then allocationWeight p z.1 L else 0

def exposedWeight (p : Parameters) (L : Allocation p) (E : Exposed p) : ℝ≥0∞ :=
  (Xi p E)⁻¹ * ∫⁻ z, fiberWeight p L E z ∂matchingRaw p E

theorem measurable_fiberWeight (p : Parameters) (hs : standing p) (L : Allocation p) :
    Measurable (fun q : Exposed p × Marked p => fiberWeight p L q.1 q.2) := by
  have he := SFLean.Full.W.LNX041.exposed_graph_measurable p
    (SFLean.Full.W.LNX035.measurable_expose p)
  exact Measurable.ite (((SFLean.Full.W.LNX035.selected_borel p hs.1.1).preimage
    measurable_snd).inter he)
    ((measurable_allocationWeight p L).comp measurable_snd.fst) measurable_const

theorem measurable_matchingRaw (p : Parameters) : Measurable (matchingRaw p) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [matchingRaw, Measure.sum_apply _ hA]
  exact Measurable.tsum fun π => (Measure.measurable_coe hA).comp
    (SFLean.Full.W.LNX039.measurable_matchingMeasure p π)

theorem measurable_matching_test (p : Parameters) (f : Exposed p × Marked p → ℝ≥0∞)
    (hf : Measurable f) : Measurable (fun E => ∫⁻ z, f (E,z) ∂matchingRaw p E) := by
  have hg := SFLean.Full.W.CC01.Dens.measurable_graph_family (matchingRaw p)
    (measurable_matchingRaw p) (SFLean.Full.W.LNX038.matchingRaw_finite p)
  convert (Measure.measurable_lintegral hf).comp hg using 1
  funext E
  exact (lintegral_map hf measurable_prodMk_left).symm

theorem measurable_exposedWeight (p : Parameters) (hs : standing p) (L : Allocation p) :
    Measurable (exposedWeight p L) := by
  have hmass : Measurable (Xi p) :=
    (Measure.measurable_coe MeasurableSet.univ).comp (measurable_matchingRaw p)
  exact hmass.inv.mul (measurable_matching_test p _ (measurable_fiberWeight p hs L))

theorem fiberWeight_constant (p : Parameters) (hs : standing p) (L : Allocation p) (E : Exposed p) :
    ∃ c : ℝ≥0∞, ∀ᵐ z ∂matchingRaw p E, fiberWeight p L E z = c := by
  by_cases hE : attained p E
  · obtain ⟨z, hz, rfl⟩ := hE
    refine ⟨allocationWeight p z.1 L, ?_⟩
    filter_upwards [matchingRaw_supported p hs
      (expose p z) ⟨z,hz,rfl⟩, matchingRaw_allocationWeight p z hz L] with z' hz' hw'
    simp only [fiberWeight, ite_eq_left hz', hw']
  · refine ⟨0, ae_of_all _ fun z => ?_⟩
    exact ite_eq_right (fun hz => hE ⟨z,hz.1,hz.2⟩)

theorem weighted_matchingRaw (p : Parameters) (hs : standing p) (L : Allocation p) (E : Exposed p) :
    (matchingRaw p E).withDensity (fiberWeight p L E) =
      exposedWeight p L E • matchingRaw p E := by
  haveI := SFLean.Full.W.LNX038.matchingRaw_finite p E
  by_cases hzero : Xi p E = 0
  · have hR : matchingRaw p E = 0 := Measure.measure_univ_eq_zero.mp hzero
    simp [hR]
  · obtain ⟨c,hc⟩ := fiberWeight_constant p hs L E
    have hint : (∫⁻ z, fiberWeight p L E z ∂matchingRaw p E) = c * Xi p E := by
      rw [lintegral_congr_ae hc, lintegral_const]
      rfl
    have hwgt : exposedWeight p L E = c := by
      rw [exposedWeight, hint, mul_left_comm,
        ENNReal.inv_mul_cancel hzero (SFLean.Full.W.LNX038.normalizer_finite p E).ne, mul_one]
    rw [withDensity_congr_ae hc, withDensity_const, hwgt]

theorem weighted_matchingRaw_test (p : Parameters) (hs : standing p) (L : Allocation p) (E : Exposed p)
    (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z * fiberWeight p L E z ∂matchingRaw p E) =
      exposedWeight p L E * ∫⁻ z, f z ∂matchingRaw p E := by
  have hpair : Measurable (fun z : Marked p => (E,z)) :=
    measurable_const.prodMk measurable_id
  have hwmeas : Measurable (fiberWeight p L E) := by
    simpa only [Function.comp_def] using (measurable_fiberWeight p hs L).comp hpair
  calc
    _ = ∫⁻ z, fiberWeight p L E z * f z ∂matchingRaw p E :=
      lintegral_congr fun z => mul_comm _ _
    _ = ∫⁻ z, f z ∂((matchingRaw p E).withDensity (fiberWeight p L E)) :=
      (lintegral_withDensity_eq_lintegral_mul _ hwmeas hf).symm
    _ = _ := by
      rw [weighted_matchingRaw p hs L E, lintegral_smul_measure, smul_eq_mul]

end SFLean.Full.W.CC01.Factor
