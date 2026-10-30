module

public import SFLean.Full.Contrib.CC01.Match.Residuals
public import SFLean.Full.Contrib.CC01.Stiffness.Residuals

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Match
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.CC01.Match

/-- Disintegration transports the encoding to raw fibers without a pointwise assumption. -/
theorem raw_encoding_carrier (hlaw : SlabLawStatement)
    {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (hp : standing p) (ha : EncodingAgreementV2 c p A) :
    ∀ᵐ E ∂exposedLaw p, ∀ᵐ z ∂matchingRaw p E,
      selected p z ∧ expose p z = E ∧
        A.seed.exposed (A.stateEquiv z) = A.expEquiv E := by
  obtain ⟨_, _, hpos, hversion, hmarkov, hbind, hconc⟩ := hlaw p hp
  let := hmarkov
  have hP : ∀ᵐ E ∂exposedLaw p, ∀ᵐ z ∂conditionalKernel p E,
      selected p z ∧ A.seed.exposed (A.stateEquiv z) = A.expEquiv (expose p z) := by
    apply Measure.ae_ae_of_ae_comp
    rw [← hbind]
    filter_upwards [(SFLean.Full.W.LTX013.SlabProbabilityStatement_holds p hp).2.2,
      SFLean.Full.W.F2LTO026.encoding_exposure ha] with z hz he
    exact ⟨hz, he⟩
  filter_upwards [hP, hconc, hpos] with E hPE hconcE hposE
  have hnorm : ∀ᵐ z ∂conditionalKernel p E,
      selected p z ∧ expose p z = E ∧
        A.seed.exposed (A.stateEquiv z) = A.expEquiv E := by
    filter_upwards [hPE, hconcE] with z hz he
    exact ⟨hz.1, he, hz.2.trans (congrArg A.expEquiv he)⟩
  rw [hversion E, conditionalLaw, ite_eq_left ⟨hposE.1.ne', hposE.2.ne⟩] at hnorm
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hposE.2.ne)).mp hnorm

theorem readout_eq_physical {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (z : Marked p) (hz : selected p z)
    (he : A.seed.exposed (A.stateEquiv z) = A.expEquiv E) :
    readout A.seed (A.pathEquiv (ContinuousMap.const Time 0)) (A.stateEquiv z) =
      physicalReadout p A E z := by
  have hr : readout A.seed (A.pathEquiv (ContinuousMap.const Time 0)) (A.stateEquiv z) =
      fixedReadout A.seed (A.pathEquiv (ContinuousMap.const Time 0)) (A.expEquiv E)
        (A.stateEquiv z) := by
    simp only [readout, fixedReadout, he]
  exact hr.trans (fixedReadout_eq_physical ha E hE z hz)

theorem raw_identification_of_coordinates
    (hcoord : CoordinateMatchingStatement) (hlaw : SlabLawStatement) :
    SFLean.Full.Contrib.CC01.Stiffness.MatchingRawIdentificationStatement := by
  intro c hc p hp A ha
  have hMF := encoding_family ha
  have hs := encoding_structure ha
  let d := A.pathEquiv (ContinuousMap.const Time 0)
  have hread := measurable_readout A.seed d hMF hs.2.2.2.2.2.1
  filter_upwards [raw_encoding_carrier hlaw hp.1 ha,
    SFLean.Full.Contrib.CC01.Stiffness.exposed_attained hp.1 ha] with E hcarrier hE
  apply (readout_measurableEmbedding A.seed d hMF hs).map_injective
  rw [Measure.map_map hread ha.1, map_embeddedRaw_readout A.seed d hMF hs]
  calc
    _ = (matchingRaw p E).map (physicalReadout p A E) := by
      apply Measure.map_congr
      filter_upwards [hcarrier] with z hz
      exact readout_eq_physical ha E hE z hz.1 hz.2.2
    _ = _ := hcoord c hc p hp A ha E hE

theorem matching_bridge_of_coordinates (hcoord : CoordinateMatchingStatement) :
    MatchingModelBridgeStatementV2 := by
  intro hlaw htable hchecks
  exact SFLean.Full.Contrib.CC01.Stiffness.matching_bridge
    (raw_identification_of_coordinates hcoord hlaw) hlaw htable hchecks

end SFLean.Full.W.CC01.Match
