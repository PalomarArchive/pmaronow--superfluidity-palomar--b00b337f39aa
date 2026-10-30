module

public import SFLean.W.RESID414S.Geometry
public import SFLean.W.RESID404.Close
public import SFLean.W.WSFK01.SmoothCore
public import SFLean.W.RESID311.Carrier

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID414S
open SFLean.Full.Contrib
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich

variable (a : AMM.Application) (ha : a.Valid)
  (σ : Assignment a.q.N (a.nstar + 1))

include ha in
theorem representative_sector_preserving :
    MeasurePreserving (representative a.q.N (SUPT.length a.q))
      ((quotientGeometry a).law.restrict (colorAllowed (quotientGeometry a) σ))
      (AMM24.sectorLaw a σ) := by
  exact (DEDUP202.representative_preserving a.q.N (SUPT.length a.q)).restrict_preimage
    (AMM18.native_colorAllowed_open a.pathJob ha.2.2 σ).measurableSet

theorem project_allowed (X : Start a.q.N) :
    projectConfiguration a.q.N (SUPT.length a.q) X ∈
      colorAllowed (quotientGeometry a) σ ↔ X ∈ colorAllowed a.pathJob.geometry σ :=
  F2SAN005.colorAllowed_canonical a.pathJob σ X

include ha in
theorem project_sector_preserving :
    MeasurePreserving (projectConfiguration a.q.N (SUPT.length a.q))
      (AMM24.sectorLaw a σ)
      ((quotientGeometry a).law.restrict (colorAllowed (quotientGeometry a) σ)) := by
  have h := (DEDUP202.project_preserving a.q.N (SUPT.length a.q)).restrict_preimage
    ((quotient_bounds a ha).2.2.2.2.2 σ)
  have he : projectConfiguration a.q.N (SUPT.length a.q) ⁻¹'
      colorAllowed (quotientGeometry a) σ = colorAllowed a.pathJob.geometry σ :=
    Set.ext (project_allowed a σ)
  rw [he] at h
  exact h

theorem representative_project_sector :
    (representative a.q.N (SUPT.length a.q) ∘
      projectConfiguration a.q.N (SUPT.length a.q)) =ᵐ[AMM24.sectorLaw a σ] id :=
  ae_restrict_of_ae (DEDUP202.representative_project_ae a.q.N (SUPT.length a.q))

def sectorEquiv : SectorSpace a.pathJob.geometry σ ≃ₗᵢ[ℂ]
    SectorSpace (quotientGeometry a) σ := by
  let hp := project_sector_preserving a ha σ
  let hr := representative_sector_preserving a ha σ
  refine LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ _ hr) (Lp.compMeasurePreservingₗ ℂ _ hp) ?_ ?_
  · apply LinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ hp f) hr,
      hr.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hp)] with X h₁ h₂
    exact h₁.trans (h₂.trans (congrArg f
      (PATH024.project_representative a.q.N (SUPT.length a.q) X)))
  · apply LinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ hr f) hp,
      hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hr),
      representative_project_sector a σ] with X h₁ h₂ h₃
    exact h₁.trans (h₂.trans (congrArg f h₃))

theorem sectorEquiv_coe (f : SectorSpace a.pathJob.geometry σ) :
    sectorEquiv a ha σ f =ᵐ[(quotientGeometry a).law.restrict
      (colorAllowed (quotientGeometry a) σ)]
      fun X => f (representative a.q.N (SUPT.length a.q) X) :=
  Lp.coeFn_compMeasurePreserving f (representative_sector_preserving a ha σ)

theorem extend_sectorEquiv (f : SectorSpace a.pathJob.geometry σ) :
    WSFK01.extendL2 (quotientGeometry a) (quotient_geometric a) σ
        (sectorEquiv a ha σ f) =
      RESID311.extendL2 a.pathJob ha.2.2 (SUPT.length a.q) rfl σ f := by
  have hG : WSFK.flatAllowed (quotientGeometry a) σ =
      RESID311.allowed a.pathJob (SUPT.length a.q) σ := rfl
  have hcoe := (WSFK01.unflatten_restrict_preserving (quotientGeometry a)
    (quotient_geometric a) σ).quasiMeasurePreserving.ae_eq_comp (sectorEquiv_coe a ha σ f)
  change ∀ᵐ x ∂(BHYP.periodicLaw (Direction a.q.N) (SUPT.length a.q)).restrict
      (WSFK.flatAllowed (quotientGeometry a) σ),
    sectorEquiv a ha σ f ((WSFK.flatten a.q.N (SUPT.length a.q)).symm x) =
      f (representative a.q.N (SUPT.length a.q)
        ((WSFK.flatten a.q.N (SUPT.length a.q)).symm x)) at hcoe
  have hcoe' := (ae_restrict_iff' (((WSFK.colorAllowed_open (quotientGeometry a)
    (quotient_geometric a) σ).preimage
      (WSFK.flatten a.q.N (SUPT.length a.q)).symm.continuous).measurableSet)).mp hcoe
  apply Lp.ext
  filter_upwards [WSFK01.extendL2_coe (quotientGeometry a) (quotient_geometric a) σ
      (sectorEquiv a ha σ f),
    RESID311.extendL2_coe a.pathJob ha.2.2 (SUPT.length a.q) rfl σ f, hcoe'] with x h₁ h₂ hc
  rw [h₁, h₂]
  by_cases hx : x ∈ RESID311.allowed a.pathJob (SUPT.length a.q) σ
  · rw [hG, indicator_of_mem hx, indicator_of_mem hx]
    exact hc hx
  · rw [hG, indicator_of_notMem hx, indicator_of_notMem hx]

theorem mapJet_extend (z : SectorJet (d := 3) a.pathJob.geometry σ) :
    Fix2.MAG.mapJet (WSFK01.extendL2 (quotientGeometry a) (quotient_geometric a) σ)
      (Fix2.MAG.mapJet (sectorEquiv a ha σ).toLinearIsometry.toContinuousLinearMap z) =
    Fix2.MAG.mapJet (RESID311.extendL2 a.pathJob ha.2.2 (SUPT.length a.q) rfl σ) z := by
  apply PiLp.ext
  intro p
  cases p <;> exact extend_sectorEquiv a ha σ _

theorem smoothCore_transport :
    Fix2.MAG.mapJet (sectorEquiv a ha σ).toLinearIsometry.toContinuousLinearMap ''
      Fix2.SAND.sectorSmoothCore a.pathJob.geometry (Fix2.SAND.pathCharts a.pathJob) σ =
    Fix2.SAND.sectorSmoothCore (quotientGeometry a)
      (SUPT.torusCharts (SUPT.length a.q)) σ := by
  have hn := RESID404.PeriodicCoreChartStatement_holds a.pathJob ha.2.2
    (SUPT.length a.q) rfl σ
  change _ = BHYP.periodicSmoothJets (Direction a.q.N) (SUPT.length a.q)
    (WSFK.flatAllowed (quotientGeometry a) σ) at hn
  have hq := WSFK01.PeriodicSmoothJetTransportStatement_holds a.q.N (a.nstar + 1)
    (SUPT.length a.q) (quotientGeometry a) (quotient_geometric a) σ
  have hinj : Function.Injective
      (fun z : SectorJet (d := 3) (quotientGeometry a) σ =>
        Fix2.MAG.mapJet (WSFK01.extendL2 (quotientGeometry a) (quotient_geometric a) σ) z) := by
    intro z w he
    apply PiLp.ext
    intro p
    cases p with
    | none =>
      exact (WSFK01.extendIsometry (quotientGeometry a) (quotient_geometric a) σ).injective
        (congrArg (fun u => u none) he)
    | some p =>
      exact (WSFK01.extendIsometry (quotientGeometry a) (quotient_geometric a) σ).injective
        (congrArg (fun u => u (some p)) he)
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have hm := hn ▸ mem_image_of_mem
      (Fix2.MAG.mapJet (RESID311.extendL2 a.pathJob ha.2.2 (SUPT.length a.q) rfl σ)) hz
    rw [← hq] at hm
    obtain ⟨w, hw, he⟩ := hm
    rw [← mapJet_extend a ha σ z] at he
    exact hinj he ▸ hw
  · intro w hw
    have hm := hq ▸ mem_image_of_mem
      (Fix2.MAG.mapJet (WSFK01.extendL2 (quotientGeometry a) (quotient_geometric a) σ)) hw
    rw [← hn] at hm
    obtain ⟨z, hz, he⟩ := hm
    refine ⟨z, hz, hinj ?_⟩
    exact (mapJet_extend a ha σ z).trans he

theorem closedCore_transport :
    Fix2.MAG.mapJet (sectorEquiv a ha σ).toLinearIsometry.toContinuousLinearMap ''
      closure (Fix2.SAND.sectorSmoothCore a.pathJob.geometry
        (Fix2.SAND.pathCharts a.pathJob) σ) =
      closure (Fix2.SAND.sectorSmoothCore (quotientGeometry a)
        (SUPT.torusCharts (SUPT.length a.q)) σ) := by
  rw [RESID311.closed_jet_image (sectorEquiv a ha σ).toLinearIsometry,
    smoothCore_transport]

end SFLean.Full.W.RESID414S
