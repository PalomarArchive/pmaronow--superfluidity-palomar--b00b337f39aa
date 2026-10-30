module

public import SFLean.Full.Contrib.CC01.Stiffness.SurgeryLeaves
public import SFLean.Full.Contrib.CC01.NormalCloseResponse
public import SFLean.W.F2LTO025.RawLaw
public import SFLean.W.F2LTO026.Support
public import SFLean.W.LTX013.Probability
public import SFLean.W.LTX063.AccessMeasurable
public import SFLean.W.LTX079.ResponseBridge
public import SFLean.W.CC01.HalfTrace.SpectralTrace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology Classical

namespace SFLean.Full.Contrib.CC01.Stiffness
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

/-- The unnormalized physical matching measure agrees with the coded fiber sum. -/
def MatchingRawIdentificationStatement : Prop :=
  ∀ c, PreparedV2 c → ∀ p, ScaledInput c p → ∀ A : SurgeryAdapter p,
    EncodingAgreementV2 c p A → ∀ᵐ E ∂exposedLaw p,
      (matchingRaw p E).map A.stateEquiv =
        SFLean.Full.W.F2LTO025.embeddedRaw A.seed (A.expEquiv E)

/-- Joint measurability of the literal variable-fiber likelihood. -/
def SurgeryLikelihoodMeasurableStatement : Prop :=
  ∀ S : SFLean.SkeletonB.SurgeryModel,
    S.MatchingLaws → S.AnalyticLaws → SFLean.SkeletonB.GoodSetLaws S →
    S.ConstructionLaws → ∀ rc K, SFLean.SkeletonB.H5 S rc K →
      ∀ a, Measurable (Function.uncurry (S.likelihood a))

theorem exposed_attained {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (hp : standing p) (ha : EncodingAgreementV2 c p A) :
    ∀ᵐ E ∂exposedLaw p, attained p E := by
  have ht := SFLean.Full.W.F2LTO026.attained_of_slab_probability
    SFLean.Full.W.LTX013.SlabProbabilityStatement_holds hp ha
  rw [SFLean.Full.W.F2LTO026.encoding_exposed_law ha] at ht
  let e := SFLean.Full.W.F2LTO026.expMeasurableEquiv ha
  change ∀ᵐ E ∂(exposedLaw p).map e, attained p (e.symm E) at ht
  simpa only [e.symm_apply_apply] using e.measurableEmbedding.ae_map_iff.mp ht

theorem matching_bridge (hraw : MatchingRawIdentificationStatement) :
    SFLean.Full.Fix2.LTOR.MatchingModelBridgeStatementV2 := by
  intro hlaw _ _ c hc p hp A ha
  exact SFLean.Full.W.F2LTO025.matching_laws_of_raw_identification
    hlaw c hc p hp A ha (exposed_attained hp.1 ha) (hraw c hc p hp A ha)

theorem surgery_from_likelihood (hlike : SurgeryLikelihoodMeasurableStatement) :
    ∀ S, SFLean.SkeletonB.ThmSurgeryStatementV2 S := by
  intro S rc K p px lam εmax crec hch hi
  have hL := hlike S hi.1 hi.2.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1
    rc K hi.2.2.2.2.1
  let : IsProbabilityMeasure S.skelLaw := hi.2.2.2.2.1.2.2.2.1
  have hD : ∀ a, Measurable (S.groupDensity a) := fun a =>
    (hL a).lintegral_prod_left
  have hden : Measurable S.density :=
    measurable_const.mul (Finset.measurable_sum _ (fun a _ => hD a))
  exact SFLean.Full.Fix2.SGL.assemble_globalV2 S global_surgery_leaves hL hD hden
    rc K p px lam εmax crec hch hi

theorem stiffness_pc :
    SFLean.Full.Torus.PollockCeperleyStatement :=
  SFLean.Full.W.LTX079.pollockCeperley_of_response
    (SFLean.Full.Contrib.CC01.normal_response_package
      SFLean.Full.W.CC01.TorusDiagonalTraceStatementV2_holds).2.2

end SFLean.Full.Contrib.CC01.Stiffness
