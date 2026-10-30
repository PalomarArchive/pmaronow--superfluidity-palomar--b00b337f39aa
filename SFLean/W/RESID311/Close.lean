module

public import SFLean.Full.Contrib.RESID311.Transport
public import SFLean.W.RESID311.Carrier
public import SFLean.W.RESID311.Pairings

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.RESID311
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID311

 theorem periodic_instance (h : Contrib.BHYP.PeriodicFeynmanKacStatement)
    (a : Contrib.CMM.Application) (ha : a.Valid) (L : Length)
    (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1)) :
    Contrib.BHYP.KernelEnergyStatement (Contrib.BHYP.periodicLaw (Direction a.q.N) L)
      (domain a L σ) (form a L σ) (kernel a L σ) |sectorGap a.geometry σ| := by
  refine (h (Direction a.q.N) L (rates σ) ?_ (allowed a L σ)
    (allowed_open a ha L hgeo σ) (fun _ => sectorGap a.geometry σ)
    measurable_const _ (abs_nonneg _) (fun _ => le_rfl)).2
  intro p
  change 0 < kineticCoefficient 3 σ p.1
  cases hi : σ p.1 <;> norm_num [kineticCoefficient, hi]

 theorem kernel_eq_of_mass (hm : PeriodicBridgeMassStatement)
    (a : Contrib.CMM.Application) (ha : a.Valid) (L : Length)
    (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) :
    ∀ᵐ xy ∂(Contrib.CMM08.sectorLaw a σ).prod (Contrib.CMM08.sectorLaw a σ),
      kernel a L σ t (Contrib.RESID311.project a.q.N L xy.1)
        (Contrib.RESID311.project a.q.N L xy.2) =
      Contrib.CMM08.sectorKernel a σ t xy.1 xy.2 := by
  filter_upwards [hm a ha L hgeo σ t] with xy hxy
  have hn : mass a L σ t (Contrib.RESID311.project a.q.N L xy.1)
      (Contrib.RESID311.project a.q.N L xy.2) ≠ ⊤ :=
    hxy ▸ CMM08.sectorENN_ne_top a t.val σ xy.1 xy.2
  change (if mass a L σ t _ _ = ⊤ then 0 else ((mass a L σ t _ _).toReal : ℂ)) = _
  rw [ite_eq_right hn, hxy]
  rfl

 theorem PeriodicSectorEnergyTransportStatement_of_core_and_mass
    (hc : PeriodicSmoothCoreTransportStatement) (hm : PeriodicBridgeMassStatement) :
    Contrib.CMM08.PeriodicSectorEnergyTransportStatement := by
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
    periodic_instance h a ha L hgeo σ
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

 theorem PeriodicBridgeMassStatement_of_singleLift (h : SingleLiftBridgeMassStatement) :
    PeriodicBridgeMassStatement := by
  intro a ha L hgeo σ t
  have hrep : ∀ᵐ X ∂Contrib.CMM08.sectorLaw a σ,
      Contrib.RESID311.representative a.q.N L (Contrib.RESID311.project a.q.N L X) = X := by
    apply ae_restrict_of_ae
    change ∀ᵐ X ∂Thermal.Slab.positionLaw a.q.geometry a.q.N, _
    rw [hgeo]
    exact representative_project a.q.N L
  let : IsFiniteMeasure (Contrib.CMM08.sectorLaw a σ) := CMM08.sector_law_finite a ha σ
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrep,
    Measure.quasiMeasurePreserving_snd.ae hrep] with xy hx hy
  rw [mass_eq_tsum_scalarLift, hx, hy, sectorENN_eq_tsum_lifted a ha L hgeo]
  exact tsum_congr fun k => h a ha L hgeo σ t xy.1 xy.2 k

 theorem PeriodicSectorEnergyTransportStatement_of_residuals
    (hc : PeriodicSmoothCoreTransportStatement) (hb : SingleLiftBridgeMassStatement) :
    Contrib.CMM08.PeriodicSectorEnergyTransportStatement :=
  PeriodicSectorEnergyTransportStatement_of_core_and_mass hc
    (PeriodicBridgeMassStatement_of_singleLift hb)

end SFLean.Full.W.RESID311
