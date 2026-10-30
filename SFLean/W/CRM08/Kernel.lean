module

public import SFLean.W.CRM08.Carrier

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.CRM08
open SFLean.Full.Contrib.BHYP

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem kernelPair_transport (μ : Measure X) (ν : Measure Y) [SFinite μ]
    (F : X → Y) (hF : MeasurePreserving F μ ν)
    (S : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (hS : ∀ f : Lp ℂ 2 μ, ∀ᵐ x ∂μ, S f (F x) = f x)
    (K : X → X → ℂ) (L : Y → Y → ℂ)
    (hK : ∀ x y, K x y = L (F x) (F y)) (f g : Lp ℂ 2 μ)
    (hint : Integrable (kernelPair ν L (S f) (S g)) (ν.prod ν)) :
    Integrable (kernelPair μ K f g) (μ.prod μ) ∧
      (∫ z, kernelPair ν L (S f) (S g) z ∂(ν.prod ν)) =
        ∫ z, kernelPair μ K f g z ∂(μ.prod μ) := by
  have hp := hF.prod hF
  have heq : (kernelPair ν L (S f) (S g) ∘ Prod.map F F) =ᵐ[μ.prod μ]
      kernelPair μ K f g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hS g),
      Measure.quasiMeasurePreserving_snd.ae (hS f)] with z hg hf
    simp only [Function.comp_apply, kernelPair, Prod.map_fst, Prod.map_snd, hg, hf, hK]
  refine ⟨(hp.integrable_comp_of_integrable hint).congr heq, ?_⟩
  calc
    (∫ z, kernelPair ν L (S f) (S g) z ∂(ν.prod ν)) =
        ∫ z, kernelPair ν L (S f) (S g) (Prod.map F F z) ∂(μ.prod μ) := by
      rw [← hp.map_eq]
      apply integral_map hp.measurable.aemeasurable
      rw [hp.map_eq]
      exact hint.aestronglyMeasurable
    _ = ∫ z, kernelPair μ K f g z ∂(μ.prod μ) := integral_congr_ae heq

end SFLean.Full.W.CRM08
