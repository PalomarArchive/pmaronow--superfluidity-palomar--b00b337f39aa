module

public import SFLean.W.CRM08.Carrier

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM08
open SFLean.Full.Operators SFLean.Full.Contrib.BHYP

variable {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem kernelEnergy_transport (μ : Measure X) (ν : Measure Y)
    (D : Set (FormJet (Lp ℂ 2 μ) ι)) (E : Set (FormJet (Lp ℂ 2 ν) ι))
    (q : FormJet (Lp ℂ 2 μ) ι → ℝ) (q' : FormJet (Lp ℂ 2 ν) ι → ℝ)
    (K : SFLean.Full.Defs.Paths.Duration → X → X → ℂ)
    (L : SFLean.Full.Defs.Paths.Duration → Y → Y → ℂ) (M : ℝ)
    (S : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (himages : S '' (scalar '' D) = scalar '' E)
    (hform : ∀ u ∈ D, ∃ v ∈ E, scalar v = S (scalar u) ∧ q' v = q u)
    (hpairs : ∀ t (f g : Lp ℂ 2 μ),
      Integrable (kernelPair ν (L t) (S f) (S g)) (ν.prod ν) →
      Integrable (kernelPair μ (K t) f g) (μ.prod μ) ∧
        (∫ z, kernelPair ν (L t) (S f) (S g) z ∂(ν.prod ν)) =
          ∫ z, kernelPair μ (K t) f g z ∂(μ.prod μ))
    (h : KernelEnergyStatement ν E q' L M) : KernelEnergyStatement μ D q K M := by
  obtain ⟨P, hpair, hzero, hmul, hcont, hself, hnorm, hcrit, hderiv⟩ := h
  let e := physicalEquiv S D E himages
  let Q : ℝ → physicalSpace D →L[ℂ] physicalSpace D := fun t =>
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      P t ∘L e.toContinuousLinearEquiv.toContinuousLinearMap
  have he (t : ℝ) (f : physicalSpace D) : e (Q t f) = P t (e f) := by
    simp [Q]
  have hi (t : ℝ) (f g : physicalSpace D) :
      inner ℂ g (Q t f) = inner ℂ (e g) (P t (e f)) := by
    rw [← he, e.inner_map_map]
  have hlift (g : physicalSpace D) :
      (∃ v ∈ E, scalar v = (e g : Lp ℂ 2 ν)) ↔
        ∃ u ∈ D, scalar u = (g : Lp ℂ 2 μ) := by
    constructor
    · rintro ⟨v, hv, hs⟩
      have hm : S (g : Lp ℂ 2 μ) ∈ scalar '' E := ⟨v, hv, hs⟩
      rw [← himages] at hm
      obtain ⟨_, ⟨u, hu, rfl⟩, hs'⟩ := hm
      exact ⟨u, hu, S.injective hs'⟩
    · rintro ⟨u, hu, hs⟩
      have hm : S (scalar u) ∈ S '' (scalar '' D) := ⟨scalar u, ⟨u, hu, rfl⟩, rfl⟩
      rw [himages] at hm
      obtain ⟨v, hv, hv'⟩ := hm
      exact ⟨v, hv, hv'.trans (congrArg S hs)⟩
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht f g
    obtain ⟨hint, hval⟩ := hpair t ht (e f) (e g)
    obtain ⟨htrans, heq⟩ := hpairs ⟨t, ht⟩ f g hint
    exact ⟨htrans, (hi t f g).trans (hval.trans heq)⟩
  · apply ContinuousLinearMap.ext
    intro f
    apply e.injective
    rw [he, hzero]
    rfl
  · intro s t hs ht
    apply ContinuousLinearMap.ext
    intro f
    apply e.injective
    simp only [ContinuousLinearMap.comp_apply, he, hmul s t hs ht]
  · intro g
    exact e.symm.continuous.comp (hcont (e g))
  · intro t ht
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    change inner ℂ (Q t f) g = inner ℂ f (Q t g)
    calc
      inner ℂ (Q t f) g = inner ℂ (e (Q t f)) (e g) := (e.inner_map_map _ _).symm
      _ = inner ℂ (P t (e f)) (e g) := by rw [he]
      _ = inner ℂ (e f) (P t (e g)) := (hself t ht).isSymmetric (e f) (e g)
      _ = inner ℂ f (Q t g) := (hi t g f).symm
  · intro t ht g
    simpa only [← he, e.norm_map] using hnorm t ht (e g)
  · intro g
    simpa only [← hi, e.norm_map] using (hcrit (e g)).trans (hlift g)
  · intro u hu g hs
    obtain ⟨v, hv, hvs, hvq⟩ := hform u hu
    have hvscalar : scalar v = (e g : Lp ℂ 2 ν) := hvs.trans (congrArg S hs)
    simpa only [← hi, e.norm_map, hvq] using hderiv v hv (e g) hvscalar

end SFLean.Full.W.CRM08
