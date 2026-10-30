module

public import SFLean.W.F2LTO026.Carrier
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO026
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem ae_exists_preimage {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y} (hf : Measurable f)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂μ.map f, ∃ x, P x ∧ f x = y := by
  have hg : MeasurableEmbedding (fun x : X => (f x, x)) :=
    (hf.prodMk measurable_id).measurableEmbedding
      (fun x z h => congrArg Prod.snd h)
  have hj : ∀ᵐ z ∂μ.map (fun x => (f x, x)), P z.2 ∧ f z.2 = z.1 :=
    hg.ae_map_iff.mpr (hP.mono fun x hx => ⟨hx, rfl⟩)
  have heq := compProd_map_condDistrib (μ := μ) hf.aemeasurable
    (measurable_id.aemeasurable : AEMeasurable (id : X → X) μ)
  have hj' : ∀ᵐ z ∂(μ.map f) ⊗ₘ condDistrib (id : X → X) f μ,
      P z.2 ∧ f z.2 = z.1 := heq.symm ▸ hj
  filter_upwards [Measure.ae_ae_of_ae_compProd hj'] with y hy
  exact hy.exists

def stateMeasurableEquiv {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) : Marked p ≃ᵐ (model A).X where
  toEquiv := A.stateEquiv
  measurable_toFun := h.1
  measurable_invFun := h.2.1

theorem encoding_state_law {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) :
    (model A).μ = (markedSlab p).map A.stateEquiv := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hμ, _⟩
  exact hμ

theorem encoding_exposure {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) :
    ∀ᵐ z ∂markedSlab p,
      (model A).exposed (A.stateEquiv z) = A.expEquiv (expose p z) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hx, _⟩
  exact hx

theorem encoding_expose_aemeasurable {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) : AEMeasurable (expose p) (markedSlab p) := by
  have hstruct := encoding_structure h
  have hf : AEMeasurable (fun z => A.expEquiv (expose p z)) (markedSlab p) :=
    (hstruct.2.2.2.2.2.1.comp h.1).aemeasurable.congr (encoding_exposure h)
  have hg := h.2.2.2.1.comp_aemeasurable hf
  simpa only [Function.comp_def, A.expEquiv.symm_apply_apply] using hg

theorem encoding_pushforward {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) : (model A).μ.map (model A).exposed = (model A).ν := by
  calc
    _ = ((markedSlab p).map A.stateEquiv).map (model A).exposed :=
      congrArg (fun μ => μ.map (model A).exposed) (encoding_state_law h)
    _ = (markedSlab p).map ((model A).exposed ∘ A.stateEquiv) :=
      Measure.map_map (encoding_structure h).2.2.2.2.2.1 h.1
    _ = (markedSlab p).map (fun z => A.expEquiv (expose p z)) :=
      Measure.map_congr (encoding_exposure h)
    _ = (exposedLaw p).map A.expEquiv :=
      (AEMeasurable.map_map_of_aemeasurable h.2.2.1.aemeasurable
        (encoding_expose_aemeasurable h)).symm
    _ = _ := (encoding_exposed_law h).symm

theorem attained_of_slab_probability (hprob : SlabProbabilityStatement)
    {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (hp : standing p) (h : EncodingAgreementV2 c p A) :
    ∀ᵐ E ∂(model A).ν, attained p (A.expEquiv.symm E) := by
  let S := model A
  let e := stateMeasurableEquiv h
  have hstruct := encoding_structure h
  letI := hstruct.2.2.1
  letI := hstruct.2.2.2.1
  letI : Nonempty S.X := ⟨A.stateEquiv (defaultMarked p)⟩
  letI := (hprob p hp).2.1
  letI : IsProbabilityMeasure S.μ := by
    rw [encoding_state_law h]
    infer_instance
  have hsource : ∀ᵐ x ∂S.μ, selected p (e.symm x) ∧
      S.exposed x = A.expEquiv (expose p (e.symm x)) := by
    rw [encoding_state_law h]
    change ∀ᵐ x ∂(markedSlab p).map e, selected p (e.symm x) ∧
      S.exposed x = A.expEquiv (expose p (e.symm x))
    apply e.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [(hprob p hp).2.2, encoding_exposure h] with z hz hx
    simpa only [e.symm_apply_apply] using
      (And.intro hz hx : selected p z ∧ S.exposed (e z) = A.expEquiv (expose p z))
  have hs := ae_exists_preimage S.μ hstruct.2.2.2.2.2.1 hsource
  rw [encoding_pushforward h] at hs
  filter_upwards [hs] with E hE
  obtain ⟨x, ⟨hsel, hexp⟩, hx⟩ := hE
  refine ⟨e.symm x, hsel, ?_⟩
  have he : A.expEquiv (expose p (e.symm x)) = E := hexp.symm.trans hx
  exact A.expEquiv.injective (he.trans (A.expEquiv.apply_symm_apply E).symm)

theorem analytic_bridge_of_slab_probability (hprob : SlabProbabilityStatement) :
    AnalyticModelBridgeStatementV2 := by
  intro hm _ ht _ c hc p hp A h
  exact analytic_laws_of_attained hm ht hc hp h (attained_of_slab_probability hprob hp.1 h)

end SFLean.Full.W.F2LTO026
