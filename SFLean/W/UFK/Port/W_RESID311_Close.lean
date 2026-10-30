module

public import SFLean.W.RESID311.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM08_Energy

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID311


set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID311

theorem P_W_RESID311_periodic_instance (h : SFLean.Full.Contrib.UFK.PeriodicStatement)
    (a : Contrib.CMM.Application) (ha : a.Valid) (L : Length)
    (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1)) :
    Contrib.BHYP.KernelEnergyStatement (Contrib.BHYP.periodicLaw (Direction a.q.N) L)
      (domain a L σ) (form a L σ) (kernel a L σ) |sectorGap a.geometry σ| := by
  refine (h a.q.N L (rates σ) (rates13_periodic σ) (allowed a L σ)
    (allowed_open a ha L hgeo σ) (fun _ => sectorGap a.geometry σ)
    measurable_const _ (abs_nonneg _) (fun _ => le_rfl)).2

theorem P_W_RESID311_PeriodicSectorEnergyTransportStatement_of_core_and_mass
    (hc : PeriodicSmoothCoreTransportStatement) (hm : PeriodicBridgeMassStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CMM08_PeriodicSectorEnergyTransportStatement := by
  intro h a ha L hgeo σ
  let U := extendIsometry a ha L hgeo σ
  have hj : Fix2.MAG.mapJet U.toContinuousLinearMap '' Contrib.CMM08.sectorDomain a σ =
      domain a L σ := by
    change Fix2.MAG.mapJet U.toContinuousLinearMap ''
      closure (Fix2.SAND.sectorSmoothCore a.geometry (Fix2.SAND.pathCharts a) σ) =
        closure (Contrib.BHYP.periodicSmoothJets (Direction a.q.N) L (allowed a L σ))
    rw [closed_jet_image]
    exact congrArg closure (hc a ha L hgeo σ)
  let e := physicalEquiv U (Contrib.CMM08.sectorDomain a σ) (domain a L σ) hj
  obtain ⟨P, hpair, hzero, hcomp, hcont, hself, hbound, hdom, hval⟩ :=
    SFLean.Full.W.UFK.P_W_RESID311_periodic_instance h a ha L hgeo σ
  let Q : ℝ → Operators.physicalSpace (Contrib.CMM08.sectorDomain a σ) →L[ℂ]
      Operators.physicalSpace (Contrib.CMM08.sectorDomain a σ) :=
    fun t => e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((P t).comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  have hQ (t : ℝ) (f : Operators.physicalSpace (Contrib.CMM08.sectorDomain a σ)) :
      e (Q t f) = P t (e f) := e.apply_symm_apply _
  have hinner (t : ℝ) (f g : Operators.physicalSpace (Contrib.CMM08.sectorDomain a σ)) :
      inner ℂ g (Q t f) = inner ℂ (e g) (P t (e f)) := by
    rw [← e.inner_map_map g (Q t f), hQ]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht f g
    obtain ⟨hi, hp⟩ := hpair t ht (e f) (e g)
    have htr := kernelPair_transport a ha L hgeo σ (kernel a L σ ⟨t, ht⟩)
      (Contrib.CMM08.sectorKernel a σ ⟨t, ht⟩)
      (CMM08.measurable_sector a ha t σ)
      (kernel_eq_of_mass hm a ha L hgeo σ ⟨t, ht⟩) f g hi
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
    simpa only [e.symm.norm_map, e.norm_map] using hbound t ht (e g)
  · intro g
    have hd := scalar_domain_transport U (Contrib.CMM08.sectorDomain a σ)
      (domain a L σ) hj g
    simpa only [hinner, e.norm_map] using (hdom (e g)).trans hd
  · intro u hu g hus
    have hs : Operators.scalar (Fix2.MAG.mapJet U.toContinuousLinearMap u) =
        (e g : Contrib.BHYP.PeriodicL2 (Direction a.q.N) L) := congrArg U hus
    have hd := hval (Fix2.MAG.mapJet U.toContinuousLinearMap u)
      (hj ▸ mem_image_of_mem _ hu) (e g) hs
    have hq : form a L σ (Fix2.MAG.mapJet U.toContinuousLinearMap u) =
        Contrib.CMM08.sectorForm a σ u := form_transport a ha L hgeo σ u
    rw [hq] at hd
    simpa only [hinner, e.norm_map] using hd

theorem P_W_RESID311_PeriodicSectorEnergyTransportStatement_of_residuals
    (hc : PeriodicSmoothCoreTransportStatement) (hb : SingleLiftBridgeMassStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CMM08_PeriodicSectorEnergyTransportStatement :=
  SFLean.Full.W.UFK.P_W_RESID311_PeriodicSectorEnergyTransportStatement_of_core_and_mass hc
    (PeriodicBridgeMassStatement_of_singleLift hb)

end SFLean.Full.W.UFK
