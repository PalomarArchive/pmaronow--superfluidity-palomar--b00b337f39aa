module

public import SFLean.W.RESID406.Potential
public import SFLean.Full.Contrib.RESID406.Transport
public import SFLean.W.RESID311.Close
public import SFLean.W.CMM24.Measurable

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.RESID406
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib RESID406 RESID313

theorem periodic_energy (hc : RESID311.PeriodicSmoothCoreTransportStatement)
    (hf : PeriodicWeightedFormStatement) (hk : PeriodicWeightedKernelStatement)
    (h : BHYP.PeriodicFeynmanKacStatement) (a : CMM.Application) (ha : a.Valid)
    (L : Length) (hgeo : a.q.geometry = .torus L) (V : R3 → ℝ)
    (hV : Thermal.Slab.boundedField a.q.geometry V)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    BHYP.KernelEnergyStatement (CMM24.sectorLaw a σ) (CMM08.sectorDomain a σ)
      (weightedSectorForm a V σ) (weightedSectorKernel a V σ) (energyBound a) := by
  change BHYP.KernelEnergyStatement (CMM08.sectorLaw a σ) (CMM08.sectorDomain a σ)
    (weightedSectorForm a V σ) (weightedSectorKernel a V σ) (energyBound a)
  have hp : ∀ p, 0 < RESID311.rates σ p := by
    intro p
    change 0 < kineticCoefficient 3 σ p.1
    cases hi : σ p.1 <;> norm_num [kineticCoefficient, hi]
  have hfk := (h (Direction a.q.N) L (RESID311.rates σ) hp
    (RESID311.allowed a L σ) (W.RESID311.allowed_open a ha L hgeo σ)
    (periodicPotential a V L σ) (periodicPotential_measurable a V hV L σ)
    (energyBound a) (W.RESID313.energyBound_nonneg a)
    (fun x => potential_bound a V hV σ (RESID311.representative a.q.N L x))).2
  change BHYP.KernelEnergyStatement (BHYP.periodicLaw (Direction a.q.N) L)
    (RESID311.domain a L σ)
    (BHYP.scalarForm (BHYP.periodicLaw (Direction a.q.N) L) (RESID311.rates σ)
      (periodicPotential a V L σ))
    (BHYP.periodicKernel (Direction a.q.N) L (RESID311.rates σ)
      (RESID311.allowed a L σ) (periodicPotential a V L σ)) (energyBound a) at hfk
  let U := W.RESID311.extendIsometry a ha L hgeo σ
  have hj : Fix2.MAG.mapJet U.toContinuousLinearMap '' CMM08.sectorDomain a σ =
      RESID311.domain a L σ := by
    change Fix2.MAG.mapJet U.toContinuousLinearMap ''
      closure (Fix2.SAND.sectorSmoothCore a.geometry (Fix2.SAND.pathCharts a) σ) =
        closure (BHYP.periodicSmoothJets (Direction a.q.N) L (RESID311.allowed a L σ))
    rw [W.RESID311.closed_jet_image]
    exact congrArg closure (hc a ha L hgeo σ)
  let e := W.RESID311.physicalEquiv U (CMM08.sectorDomain a σ) (RESID311.domain a L σ) hj
  obtain ⟨P, hpair, hzero, hcomp, hcont, hself, hbound, hdom, hval⟩ := hfk
  let Q : ℝ → Operators.physicalSpace (CMM08.sectorDomain a σ) →L[ℂ]
      Operators.physicalSpace (CMM08.sectorDomain a σ) :=
    fun t => e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((P t).comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  have hQ (t : ℝ) (f : Operators.physicalSpace (CMM08.sectorDomain a σ)) :
      e (Q t f) = P t (e f) := e.apply_symm_apply _
  have hinner (t : ℝ) (f g : Operators.physicalSpace (CMM08.sectorDomain a σ)) :
      inner ℂ g (Q t f) = inner ℂ (e g) (P t (e f)) := by
    rw [← e.inner_map_map g (Q t f), hQ]
  have henorm (f : Operators.physicalSpace (CMM08.sectorDomain a σ)) : ‖e f‖ = ‖f‖ := e.norm_map f
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht f g
    obtain ⟨hi, hp⟩ := hpair t ht (e f) (e g)
    have hmeas : Measurable (fun z : Start a.q.N × Start a.q.N =>
        weightedSectorKernel a V σ ⟨t, ht⟩ z.1 z.2) :=
      Complex.measurable_ofReal.comp ((W.CMM24.measurable_mixedFieldKernel a ha V hV t σ).ennreal_toReal)
    have htr := W.RESID311.kernelPair_transport a ha L hgeo σ
      (BHYP.periodicKernel (Direction a.q.N) L (RESID311.rates σ)
        (RESID311.allowed a L σ) (periodicPotential a V L σ) ⟨t, ht⟩)
      (weightedSectorKernel a V σ ⟨t, ht⟩) hmeas (hk a ha L hgeo V hV σ ⟨t, ht⟩) (f : SectorSpace a.geometry σ) (g : SectorSpace a.geometry σ) hi
    exact ⟨htr.1, (hinner t f g).trans (hp.trans htr.2)⟩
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
    rw [hcomp s t hs ht]
    rfl
  · intro g
    exact e.symm.continuous.comp (hcont (e g))
  · intro t ht
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    change inner ℂ (Q t f) g = inner ℂ f (Q t g)
    rw [← e.inner_map_map (Q t f) g, ← e.inner_map_map f (Q t g), hQ, hQ]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hself t ht)) (e f) (e g)
  · intro t ht g
    change ‖e.symm (P t (e g))‖ ≤ _
    calc
      ‖e.symm (P t (e g))‖ = ‖P t (e g)‖ := e.symm.norm_map _
      _ ≤ Real.exp (energyBound a * t) * ‖e g‖ := hbound t ht (e g)
      _ = _ := by rw [henorm]
  · intro g
    have hd := W.RESID311.scalar_domain_transport U (CMM08.sectorDomain a σ)
      (RESID311.domain a L σ) hj (g : SectorSpace a.geometry σ)
    simpa only [hinner, henorm g] using (hdom (e g)).trans hd
  · intro u hu g hus
    have hs : Operators.scalar (Fix2.MAG.mapJet U.toContinuousLinearMap u) =
        (e g : BHYP.PeriodicL2 (Direction a.q.N) L) := congrArg U hus
    have hu' : Fix2.MAG.mapJet U.toContinuousLinearMap u ∈ RESID311.domain a L σ :=
      hj ▸ mem_image_of_mem _ hu
    have hd := hval (Fix2.MAG.mapJet U.toContinuousLinearMap u) hu' (e g) hs
    have hq : BHYP.scalarForm (BHYP.periodicLaw (Direction a.q.N) L) (RESID311.rates σ)
        (periodicPotential a V L σ) (Fix2.MAG.mapJet U.toContinuousLinearMap u) =
        weightedSectorForm a V σ u := hf a ha L hgeo V hV σ u
    rw [hq] at hd
    simpa only [hinner, henorm g] using hd

end SFLean.Full.W.RESID406
