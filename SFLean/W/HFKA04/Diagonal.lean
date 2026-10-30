module

public import SFLean.W.HFKA04.Carrier
public import SFLean.W.HFKA04.Pairings

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA04

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA

theorem EuclideanDiagonalTransportStatement_holds :
    SFLean.Full.Contrib.HFKA.EuclideanDiagonalTransportStatement := by
  intro ι _ _ κ hκ G _hG h
  obtain ⟨P, hkernel, hzero, hsemigroup, hcontinuous, hself, hbound, hcriterion, hderivative⟩ := h
  let e := physicalUnitary κ hκ G
  let Q : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G) := fun t =>
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((P t).comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  have hQ (t : ℝ) (f : Operators.physicalSpace (euclideanFormDomain ι G)) :
      e (Q t f) = P t (e f) := by
    exact e.apply_symm_apply _
  have hinner (t : ℝ) (f g : Operators.physicalSpace (euclideanFormDomain ι G)) :
      inner ℂ g (Q t f) = inner ℂ (e g) (P t (e f)) := by
    rw [← e.inner_map_map g (Q t f), hQ]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht f g
    obtain ⟨hki, hke⟩ := hkernel t ht (e f) (e g)
    have hk := kernelPair_transport κ hκ G ⟨t, ht⟩ f g hki
    exact ⟨hk.1, (hinner t f g).trans (hke.trans hk.2.symm)⟩
  · apply ContinuousLinearMap.ext
    intro f
    apply e.injective
    rw [hQ, hzero]
    rfl
  · intro s t hs ht
    apply ContinuousLinearMap.ext
    intro f
    apply e.injective
    simp only [ContinuousLinearMap.comp_apply, hQ]
    rw [hsemigroup s t hs ht]
    rfl
  · intro g
    exact e.symm.continuous.comp (hcontinuous (e g))
  · intro t ht
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    change inner ℂ (Q t f) g = inner ℂ f (Q t g)
    rw [← e.inner_map_map (Q t f) g, ← e.inner_map_map f (Q t g), hQ, hQ]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hself t ht)) (e f) (e g)
  · intro t ht g
    calc
      ‖Q t g‖ = ‖P t (e g)‖ := by rw [← e.norm_map (Q t g), hQ]
      _ ≤ Real.exp (0*t) * ‖e g‖ := hbound t ht (e g)
      _ = Real.exp (0*t) * ‖g‖ := by rw [e.norm_map]
  · intro g
    have hrepr : (∃ u ∈ euclideanFormDomain ι (scaledDomain κ G),
        Operators.scalar u = (e g : EuclideanL2 ι)) ↔
        ∃ u ∈ euclideanFormDomain ι G, Operators.scalar u = (g : EuclideanL2 ι) := by
      constructor
      · rintro ⟨u, hu, hus⟩
        refine ⟨(scaleJet κ hκ).symm u, scaleJet_symm_formDomain κ hκ G hu, ?_⟩
        rw [scaleJet_symm_scalar, hus]
        exact (scaleUnitary κ hκ).symm_apply_apply g
      · rintro ⟨u, hu, hus⟩
        refine ⟨scaleJet κ hκ u, scale_formDomain κ hκ G hu, ?_⟩
        rw [scaleJet_scalar, hus]
        rfl
    simpa only [hinner, e.norm_map] using (hcriterion (e g)).trans hrepr
  · intro u hu g hus
    have hscalar : Operators.scalar (scaleJet κ hκ u) = (e g : EuclideanL2 ι) := by
      rw [scaleJet_scalar, hus]
      rfl
    have hd := hderivative (scaleJet κ hκ u) (scale_formDomain κ hκ G hu) (e g) hscalar
    simpa only [hinner, e.norm_map, scale_formEnergy] using hd

end SFLean.Full.W.HFKA04
