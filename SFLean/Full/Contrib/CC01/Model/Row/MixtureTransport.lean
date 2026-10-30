module

public import SFLean.Full.Contrib.CC01.Model.Row.BridgeReference

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

theorem mixture_fst {E : Type*} [MeasurableSpace E]
    (η : Measure E) [IsFiniteMeasure η] (κ : Kernel E Path) [IsMarkovKernel κ]
    (f : E → R3 × R3) (hf : Measurable f) :
    ((η.compProd κ).map (fun p => (f p.1,p.2))).fst = η.map f := by
  have hT : Measurable (fun p : E × Path => (f p.1,p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  change ((η.compProd κ).map (fun p => (f p.1,p.2))).map Prod.fst = _
  rw [Measure.map_map measurable_fst hT]
  change (η.compProd κ).map (f ∘ Prod.fst) = _
  rw [← Measure.map_map hf measurable_fst, ← Measure.fst, Measure.fst_compProd]

theorem scaled_mixture_le {E : Type*} [MeasurableSpace E]
    (η : Measure E) [IsFiniteMeasure η] (κ : Kernel E Path) [IsMarkovKernel κ]
    (f : E → R3 × R3) (hf : Measurable f) (δ : Duration) (c : ℝ≥0∞)
    (hdom : ∀ᵐ e ∂η, c • κ e ≤ boundedRowKernel δ (f e)) :
    c • (η.compProd κ).map (fun p => (f p.1,p.2)) ≤
      (η.map f).compProd (boundedRowKernel δ) := by
  letI := boundedRowKernel_finite δ
  have hT : Measurable (fun p : E × Path => (f p.1,p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.smul_apply, Measure.map_apply hT hs,
    Measure.compProd_apply (hs.preimage hT),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  change c * (∫⁻ e, κ e {w | (f e,w) ∈ s} ∂η) ≤
    ∫⁻ e, boundedRowKernel δ (f e) {w | (f e,w) ∈ s} ∂η
  rw [← lintegral_const_mul]
  · apply lintegral_mono_ae
    filter_upwards [hdom] with e he
    exact he {w | (f e,w) ∈ s}
  · exact Kernel.measurable_kernel_prodMk_left (hs.preimage hT)

theorem bounds_of_finite_mixture {E : Type*} [MeasurableSpace E]
    (η : Measure E) [IsFiniteMeasure η] (κ : Kernel E Path) [IsMarkovKernel κ]
    (f : E → R3 × R3) (hf : Measurable f) (δ : Duration) (c : ℝ≥0∞)
    (hc : 0 < c) (hct : c ≠ ⊤)
    (hdom : ∀ᵐ e ∂η, dist (f e).1 (f e).2 ≤ 40 ∧
      c • κ e ≤ bridgeMeasure δ (f e).1 (f e).2) :
    let J := (η.compProd κ).map (fun p => (f p.1,p.2))
    IsFiniteMeasure J ∧ ∀ᵐ z ∂J.fst,
      dist z.1 z.2 ≤ 40 ∧ c • J.condKernel z ≤ bridgeMeasure δ z.1 z.2 := by
  have hb : ∀ᵐ e ∂η, c • κ e ≤ boundedRowKernel δ (f e) := by
    filter_upwards [hdom] with e he
    rw [boundedRowKernel_of_near δ (f e) he.1]
    exact he.2
  let J := (η.compProd κ).map (fun p => (f p.1,p.2))
  letI : IsFiniteMeasure J := inferInstance
  refine ⟨inferInstance, bounds_of_scaled_joint_le δ c hc hct J ?_⟩
  rw [show J.fst = η.map f from mixture_fst η κ f hf]
  exact scaled_mixture_le η κ f hf δ c hb

end SFLean.Full.Contrib.CC01.Model.Row
