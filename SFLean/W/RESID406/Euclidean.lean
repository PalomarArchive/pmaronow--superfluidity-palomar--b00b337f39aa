module

public import SFLean.W.RESID406.Potential
public import SFLean.Full.Contrib.RESID406.Transport
public import SFLean.W.RESID310.Energy

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID406
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib RESID406 RESID313

theorem euclidean_energy (hf : EuclideanWeightedFormStatement)
    (hk : EuclideanWeightedKernelStatement) (h : BHYP.EuclideanFeynmanKacStatement)
    (a : CMM.Application) (ha : a.Valid) (U : Set R3)
    (hgeo : a.q.geometry = .container U) (V : R3 → ℝ)
    (hV : Thermal.Slab.boundedField a.q.geometry V)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    BHYP.KernelEnergyStatement (CMM24.sectorLaw a σ) (CMM08.sectorDomain a σ)
      (weightedSectorForm a V σ) (weightedSectorKernel a V σ) (energyBound a) := by
  change BHYP.KernelEnergyStatement (CMM08.sectorLaw a σ) (CMM08.sectorDomain a σ)
    (weightedSectorForm a V σ) (weightedSectorKernel a V σ) (energyBound a)
  have hfk := h (Direction a.q.N) (WSFK.flatRates σ) (WSFK.flatRates_pos σ)
    (RESID310.flatAllowed a σ) (RESID310.flatAllowed_open a ha σ)
    (euclideanPotential a V σ) (euclideanPotential_measurable a V hV σ)
    (energyBound a) (RESID313.energyBound_nonneg a)
    (fun x => potential_bound a V hV σ (RESID310.unflatten a.q.N x))
  obtain ⟨Q, hpair, hzero, hcomp, hcont, hsa, hbound, hdom, hval⟩ := hfk
  let e := RESID310.carrierEquiv a ha U hgeo σ
  let P : ℝ → Operators.physicalSpace (CMM08.sectorDomain a σ) →L[ℂ]
      Operators.physicalSpace (CMM08.sectorDomain a σ) :=
    fun t => e.symm.conjStarAlgEquiv (Q t)
  have hinner (t : ℝ) (f g : Operators.physicalSpace (CMM08.sectorDomain a σ)) :
      inner ℂ g (P t f) = inner ℂ (e g) (Q t (e f)) := by
    change inner ℂ g (e.symm (Q t (e f))) = _
    rw [← e.inner_map_map g (e.symm (Q t (e f))), e.apply_symm_apply]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht f g
    obtain ⟨hi, hp⟩ := hpair t ht (e f) (e g)
    obtain ⟨hi', hp'⟩ := RESID310.kernelPair_transport a ha U hgeo σ _ f g hi
    have heq : (fun X Y => BHYP.euclideanKernel (Direction a.q.N)
      (WSFK.flatRates σ) (RESID310.flatAllowed a σ) (euclideanPotential a V σ) ⟨t, ht⟩
        (RESID310.flatten a.q.N X) (RESID310.flatten a.q.N Y)) = weightedSectorKernel a V σ ⟨t, ht⟩ :=
      funext fun X => funext fun Y => hk a ha U hgeo V hV σ _ X Y
    rw [heq] at hi' hp'
    exact ⟨hi', (hinner t f g).trans (hp.trans hp')⟩
  · change e.symm.conjStarAlgEquiv (Q 0) = 1
    rw [hzero]
    exact e.symm.conjStarAlgEquiv.map_one
  · intro s t hs ht
    change e.symm.conjStarAlgEquiv (Q (s+t)) = _
    rw [hcomp s t hs ht]
    exact map_mul e.symm.conjStarAlgEquiv (Q s) (Q t)
  · intro g
    exact e.symm.continuous.comp (hcont (e g))
  · intro t ht
    change star (e.symm.conjStarAlgEquiv (Q t)) = e.symm.conjStarAlgEquiv (Q t)
    exact (e.symm.conjStarAlgEquiv.map_star' (Q t)).symm.trans
      (congrArg e.symm.conjStarAlgEquiv (hsa t ht).star_eq)
  · intro t ht g
    change ‖e.symm (Q t (e g))‖ ≤ _
    simpa only [e.symm.norm_map, e.norm_map] using hbound t ht (e g)
  · intro g
    simpa only [hinner, e.norm_map] using
      (hdom (e g)).trans (RESID310.scalar_domain_transport a ha U hgeo σ g)
  · intro u hu g hs
    have hu' : Fix2.MAG.mapJet (RESID310.extendL2 a ha U hgeo σ) u ∈ RESID310.flatDomain a σ := by
      rw [← RESID310.closedDomain_image a ha U hgeo σ]
      exact mem_image_of_mem _ hu
    have hs' : Operators.scalar (Fix2.MAG.mapJet (RESID310.extendL2 a ha U hgeo σ) u) =
        (e g : BHYP.EuclideanL2 (Direction a.q.N)) := congrArg (RESID310.extendL2 a ha U hgeo σ) hs
    simpa only [hinner, e.norm_map, hf a ha U hgeo V hV σ] using hval _ hu' (e g) hs'

end SFLean.Full.W.RESID406
