module

public import SFLean.W.F2LTO025.Transport
public import SFLean.W.F2LTO025.Fibers
public import SFLean.Proofs.Surgery.B2

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO025

open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

/-- The finite matching sum embedded into the global state space. -/
def embeddedRaw (S : SFLean.SkeletonB.SurgeryModel) (E : S.Exp) : Measure S.X :=
  ∑ τ : S.I E ≃ S.J E,
    ((S.fiber E).M τ).map (fun ω => S.embed E ⟨τ, ω⟩)

/-- Embedding preserves the total mass of the finite matching sum. -/
theorem embeddedRaw_univ (S : SFLean.SkeletonB.SurgeryModel) (E : S.Exp)
    (he : Measurable (S.embed E)) : embeddedRaw S E univ = (S.fiber E).Ξ := by
  rw [embeddedRaw, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro τ _
  have hm : Measurable (fun ω : S.I E → S.Path => S.embed E ⟨τ, ω⟩) :=
    he.comp (SFLean.Surgery.measurable_state_mk τ)
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    SFLean.Surgery.Fiber.M_univ_eq_Z]

/-- Mapping the normalized fiber law commutes with its finite sum and scaling. -/
theorem map_fiber_law (S : SFLean.SkeletonB.SurgeryModel) (E : S.Exp)
    (he : Measurable (S.embed E)) :
    ((S.fiber E).μE).map (S.embed E) = (S.fiber E).Ξ⁻¹ • embeddedRaw S E := by
  rw [SFLean.Surgery.Fiber.μE, Measure.map_smul _ he.aemeasurable,
    Measure.map_finset_sum' he.aemeasurable]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  exact Measure.map_map he (SFLean.Surgery.measurable_state_mk τ)

/-- An equality of raw measures identifies the two normalizers and normalized laws. -/
theorem conditionalLaw_from_raw (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (ha : EncodingAgreementV2 c p A) (E : Exposed p)
    (hpos : 0 < Xi p E) (hfinite : Xi p E < ⊤)
    (hraw : (matchingRaw p E).map A.stateEquiv = embeddedRaw A.seed (A.expEquiv E)) :
    Xi p E = (A.seed.fiber (A.expEquiv E)).Ξ ∧
      (conditionalLaw p E).map A.stateEquiv =
        ((A.seed.fiber (A.expEquiv E)).μE).map (A.seed.embed (A.expEquiv E)) := by
  have hx := ha.1
  have hstruct := ha.2.2.2.2.2.2.2.2.2.1
  change StructuralMatchingV2 A.seed at hstruct
  have he := (hstruct.2.2.2.2.2.2.2.2.2 (A.expEquiv E)).2.2.1
  have hmass : Xi p E = (A.seed.fiber (A.expEquiv E)).Ξ := by
    calc
      Xi p E = ((matchingRaw p E).map A.stateEquiv) univ := by
        rw [Measure.map_apply hx MeasurableSet.univ, preimage_univ]
        rfl
      _ = embeddedRaw A.seed (A.expEquiv E) univ := congrArg (fun μ => μ univ) hraw
      _ = (A.seed.fiber (A.expEquiv E)).Ξ := embeddedRaw_univ A.seed _ he
  refine ⟨hmass, ?_⟩
  rw [conditionalLaw, ite_eq_left ⟨hpos.ne', hfinite.ne⟩,
    Measure.map_smul _ hx.aemeasurable, hraw, hmass, map_fiber_law A.seed _ he]

/-- The bridge follows from the two remaining physical measure calculations. -/
theorem matching_laws_of_raw_identification
    (hlaw : SlabLawStatement) (c : Choices) (hc : PreparedV2 c)
    (p : SlabParams) (hp : ScaledInput c p) (A : SurgeryAdapter p)
    (ha : EncodingAgreementV2 c p A)
    (hattained : ∀ᵐ E ∂exposedLaw p, attained p E)
    (hraw : ∀ᵐ E ∂exposedLaw p,
      (matchingRaw p E).map A.stateEquiv = embeddedRaw A.seed (A.expEquiv E)) :
    (model A).MatchingLaws := by
  apply (matching_laws_iff_fibers hlaw c hc p hp A ha).mpr
  have he := ha.2.2.1
  have hei := ha.2.2.2.1
  have hν := ha.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hκ := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change A.seed.ν = (exposedLaw p).map A.expEquiv at hν
  change (∀ᵐ E ∂exposedLaw p,
    A.seed.cond (A.expEquiv E) = (conditionalKernel p E).map A.stateEquiv) at hκ
  change ∀ᵐ E ∂A.seed.ν, SFLean.Surgery.FiberBase (A.seed.fiber E) ∧
    A.seed.cond E = ((A.seed.fiber E).μE).map (A.seed.embed E)
  let eE : Exposed p ≃ᵐ A.seed.Exp := ⟨A.expEquiv, he, hei⟩
  rw [hν]
  apply eE.measurableEmbedding.ae_map_iff.mpr
  obtain ⟨_, _, hpos, hversion, _⟩ := hlaw p hp.1
  filter_upwards [hattained, hraw, hpos, hκ] with E hE hrawE hposE hκE
  obtain ⟨hmass, hnormalized⟩ := conditionalLaw_from_raw c p A ha E hposE.1 hposE.2 hrawE
  refine ⟨⟨fiber_laws_at_attained c p A ha E hE, ?_, ?_⟩, ?_⟩
  · exact hmass ▸ hposE.1
  · exact hmass ▸ hposE.2.ne
  · exact hκE.trans ((congrArg (fun μ => μ.map A.stateEquiv) (hversion E)).trans hnormalized)

end SFLean.Full.W.F2LTO025
