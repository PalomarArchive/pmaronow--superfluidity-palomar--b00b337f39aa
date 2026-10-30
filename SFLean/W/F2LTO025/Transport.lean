module

public import SFLean.Full.Fix2.LTOR.SurgeryBridge
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO025

open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

/-- The two law identifications transport probability and the disintegration. -/
theorem transported_disintegration
    (hlaw : SlabLawStatement) (c : Choices) (p : SlabParams)
    (hp : standing p) (A : SurgeryAdapter p) (ha : EncodingAgreementV2 c p A) :
    IsProbabilityMeasure (model A).ν ∧ IsProbabilityMeasure (model A).μ ∧
      (model A).μ.map (model A).exposed = (model A).ν ∧
      SFLean.Variance.DisintegrationHolds (model A).μ (model A).exposed (model A).cond := by
  change IsProbabilityMeasure A.seed.ν ∧ IsProbabilityMeasure A.seed.μ ∧
    A.seed.μ.map A.seed.exposed = A.seed.ν ∧
    SFLean.Variance.DisintegrationHolds A.seed.μ A.seed.exposed A.seed.cond
  dsimp only [EncodingAgreementV2, StructuralMatchingV2, model, canonicalModel,
    installConstruction] at ha
  rcases ha with ⟨hx, hxi, he, hei, _, _, _, _, _, hs, _, hμ, hν, hΦ, hκ, _⟩
  rcases hs with ⟨_, _, _, _, _, hΦm, _, _, _, _⟩
  rcases hlaw p hp with ⟨hprob, hexpose, _, _, _, hbind, hconc⟩
  have hprobE : IsProbabilityMeasure (exposedLaw p) :=
    (Measure.isProbabilityMeasure_map_iff hexpose.aemeasurable).2 hprob
  have hprobν : IsProbabilityMeasure A.seed.ν := by
    rw [hν]
    exact (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 hprobE
  have hprobμ : IsProbabilityMeasure A.seed.μ := by
    rw [hμ]
    exact (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 hprob
  have hmap : A.seed.μ.map A.seed.exposed = A.seed.ν := by
    rw [hμ, Measure.map_map hΦm hx, hν, exposedLaw, Measure.map_map he hexpose]
    exact Measure.map_congr hΦ
  have hcomposition : A.seed.cond ∘ₘ A.seed.ν = A.seed.μ := by
    calc
      A.seed.cond ∘ₘ A.seed.ν =
          (exposedLaw p).bind (fun E => A.seed.cond (A.expEquiv E)) := by
        rw [hν]
        rw [Measure.bind, Measure.map_map A.seed.cond.measurable he]
        rfl
      _ = (exposedLaw p).bind
          (fun E => (conditionalKernel p E).map A.stateEquiv) :=
        Measure.bind_congr_right hκ
      _ = ((conditionalKernel p).map A.stateEquiv) ∘ₘ exposedLaw p := by
        congr 1
        funext E
        exact (Kernel.map_apply _ hx E).symm
      _ = ((conditionalKernel p ∘ₘ exposedLaw p).map A.stateEquiv) :=
        (Measure.map_comp _ _ hx).symm
      _ = A.seed.μ := by rw [← hbind, hμ]
  have hΦfiber : ∀ᵐ E ∂exposedLaw p, ∀ᵐ z ∂conditionalKernel p E,
      A.seed.exposed (A.stateEquiv z) = A.expEquiv (expose p z) := by
    apply Measure.ae_ae_of_ae_comp
    rwa [← hbind]
  let eE : Exposed p ≃ᵐ A.seed.Exp := ⟨A.expEquiv, he, hei⟩
  let eX : Marked p ≃ᵐ A.seed.X := ⟨A.stateEquiv, hx, hxi⟩
  have hconcentration : ∀ᵐ E ∂A.seed.ν,
      ∀ᵐ x ∂A.seed.cond E, A.seed.exposed x = E := by
    rw [hν]
    apply eE.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hΦfiber, hconc, hκ] with E hΦE hE hκE
    change ∀ᵐ x ∂A.seed.cond (A.expEquiv E),
      A.seed.exposed x = A.expEquiv E
    erw [hκE]
    apply eX.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hΦE, hE] with z hz hze
    exact hz.trans (congrArg A.expEquiv hze)
  refine ⟨hprobν, hprobμ, hmap, ?_⟩
  simpa only [SFLean.Variance.DisintegrationHolds, hmap] using
    (And.intro hconcentration hcomposition)

/-- The selected group size guarantees the frozen minimum threshold. -/
theorem threshold_ge_four (c : Choices) (hc : PreparedV2 c) :
    4 ≤ threshold c.toGroupChoice := by
  have hsize := hc.1.1.2.1
  change 4 ≤ ⌊usefulFraction c.toThermalChoice * c.M / 4⌋₊
  apply Nat.le_floor
  norm_num at *
  linarith

/-- All-space row laws and numerical guards are already part of the encoding. -/
theorem transported_rows
    (c : Choices) (hc : PreparedV2 c) (p : SlabParams) (hp : standing p)
    (A : SurgeryAdapter p) (ha : EncodingAgreementV2 c p A) :
    1 ≤ (model A).m ∧ 1 ≤ (model A).M ∧ 4 ≤ (model A).mst ∧
    (∀ E, ((model A).rows E).Λact = (model A).active ∧
      ((model A).rows E).M = (model A).M ∧
      ((model A).rows E).mstar = (model A).mst ∧
      SFLean.Surgery.RowLaws ((model A).rows E) ∧
      (∀ i, ((model A).rows E).grp i ∈ Finset.Icc 1 (model A).m) ∧
      Measurable ((model A).embed E) ∧
      (∀ y, (model A).exposed ((model A).embed E y) = E) ∧
      (∀ x, (model A).exposed x = E → ∃ y, (model A).embed E y = x) ∧
      Function.Injective ((model A).embed E)) := by
  rcases ha with ⟨_, _, _, _, _, _, _, _, _, hs, _, _, _, _, _, hm, hM, hmst,
    _, hrows, _⟩
  have hr := hs.2.2.2.2.2.2.2.2.2
  refine ⟨by rw [hm]; exact hp.2.2.2.2.2.2.2.2.1,
    by rw [hM]; exact hp.2.2.2.2.2.2.2.2.2,
    by rw [hmst]; exact threshold_ge_four c hc, ?_⟩
  intro E
  exact ⟨(hrows E).1, (hrows E).2.1.trans hM.symm,
    (hrows E).2.2.trans hmst.symm, hr E⟩

/-- The remaining content of matching is precisely its last fiber-law clause. -/
theorem matching_laws_iff_fibers
    (hlaw : SlabLawStatement) (c : Choices) (hc : PreparedV2 c)
    (p : SlabParams) (hp : ScaledInput c p) (A : SurgeryAdapter p)
    (ha : EncodingAgreementV2 c p A) :
    (model A).MatchingLaws ↔
      (∀ᵐ E ∂(model A).ν, SFLean.Surgery.FiberBase ((model A).fiber E) ∧
        (model A).cond E = (((model A).fiber E).μE).map ((model A).embed E)) := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf⟩
    exact hf
  · intro hf
    obtain ⟨hν, hμ, hmap, hdis⟩ := transported_disintegration hlaw c p hp.1 A ha
    obtain ⟨hm, hM, hmst, hrows⟩ := transported_rows c hc p hp.1 A ha
    rcases ha with ⟨_, _, _, _, _, _, _, _, hMF, hs, _⟩
    rcases hs with ⟨_, hC, hE, hX, hP, hexp, hκ, hgeom, hfiber, _⟩
    exact ⟨hMF, hC, hE, hX, hP, hν, hμ, hexp, hmap, hκ, hdis,
      hm, hM, hmst, hgeom, hfiber, hrows, hf⟩

end SFLean.Full.W.F2LTO025
