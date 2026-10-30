module

public import SFLean.W.RESID310.Carrier
public import SFLean.W.RESID310.Pairings
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID310
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM08

theorem energy_of_kernel (h : Contrib.BHYP.EuclideanFeynmanKacStatement)
    (a : Contrib.CMM.Application) (ha : a.Valid)
    (U : Set R3) (hgeo : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar + 1))
    (hk : ∀ t X Y, Contrib.BHYP.euclideanKernel (Direction a.q.N)
      (WSFK.flatRates σ) (flatAllowed a σ) (fun _ => sectorGap a.geometry σ) t
        (flatten a.q.N X) (flatten a.q.N Y) = sectorKernel a σ t X Y) :
    NativeSectorEnergyStatement a σ := by
  have hfk := h (Direction a.q.N) (WSFK.flatRates σ) (WSFK.flatRates_pos σ)
    (flatAllowed a σ) (flatAllowed_open a ha σ) (fun _ => sectorGap a.geometry σ)
    measurable_const |sectorGap a.geometry σ| (abs_nonneg _)
    (fun _ => le_refl _)
  obtain ⟨Q, hpair, hzero, hcomp, hcont, hsa, hbound, hdom, hval⟩ := hfk
  let e := carrierEquiv a ha U hgeo σ
  let P : ℝ → Operators.physicalSpace (sectorDomain a σ) →L[ℂ]
      Operators.physicalSpace (sectorDomain a σ) :=
    fun t => e.symm.conjStarAlgEquiv (Q t)
  have hinner (t : ℝ) (f g : Operators.physicalSpace (sectorDomain a σ)) :
      inner ℂ g (P t f) = inner ℂ (e g) (Q t (e f)) := by
    change inner ℂ g (e.symm (Q t (e f))) = _
    rw [← e.inner_map_map g (e.symm (Q t (e f))), e.apply_symm_apply]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht f g
    obtain ⟨hi, hp⟩ := hpair t ht (e f) (e g)
    obtain ⟨hi', hp'⟩ := kernelPair_transport a ha U hgeo σ _ f g hi
    have heq : (fun X Y => Contrib.BHYP.euclideanKernel (Direction a.q.N)
      (WSFK.flatRates σ) (flatAllowed a σ) (fun _ => sectorGap a.geometry σ) ⟨t, ht⟩
        (flatten a.q.N X) (flatten a.q.N Y)) = sectorKernel a σ ⟨t, ht⟩ :=
      funext fun X => funext fun Y => hk _ X Y
    rw [heq] at hi' hp'
    exact ⟨hi', (hinner t f g).trans (hp.trans hp')⟩
  · change e.symm.conjStarAlgEquiv (Q 0) = 1
    rw [hzero]
    exact e.symm.conjStarAlgEquiv.map_one
  · intro s t hs ht
    change e.symm.conjStarAlgEquiv (Q (s+t)) = _
    rw [hcomp s t hs ht]
    exact e.symm.conjStarAlgEquiv.map_mul (Q s) (Q t)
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
      (hdom (e g)).trans (scalar_domain_transport a ha U hgeo σ g)
  · intro u hu g hs
    have hu' : Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) u ∈ flatDomain a σ := by
      rw [← closedDomain_image a ha U hgeo σ]
      exact mem_image_of_mem _ hu
    have hs' : Operators.scalar (Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) u) =
        (e g : Contrib.BHYP.EuclideanL2 (Direction a.q.N)) :=
      congrArg (extendL2 a ha U hgeo σ) hs
    simpa only [hinner, e.norm_map, scalarForm_transport a ha U hgeo σ] using
      hval _ hu' (e g) hs'

end SFLean.Full.W.RESID310
