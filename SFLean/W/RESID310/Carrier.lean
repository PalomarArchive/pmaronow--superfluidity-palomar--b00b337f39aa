module

public import SFLean.W.RESID310.SmoothCore
public import SFLean.W.CMM07.Density
public import SFLean.W.WSFK01.FormValue

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID310
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM08

variable (a : Contrib.CMM.Application) (ha : a.Valid)
  (U : Set R3) (hgeo : a.q.geometry = .container U)
  (σ : Assignment a.q.N (a.nstar + 1))

abbrev flatDomain := Contrib.BHYP.euclideanFormDomain (Direction a.q.N) (flatAllowed a σ)
abbrev flatCarrier := Operators.physicalSpace (flatDomain a σ)

theorem closedDomain_image :
    Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) '' sectorDomain a σ = flatDomain a σ :=
  closedJet_image a ha U hgeo σ

theorem extendL2_mem_carrier (f : SectorSpace a.geometry σ) :
    extendL2 a ha U hgeo σ f ∈ flatCarrier a σ := by
  have hsub : Operators.physicalSpace (sectorDomain a σ) ≤
      (flatCarrier a σ).comap (extendL2 a ha U hgeo σ).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      apply Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      refine ⟨Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) z, ?_, rfl⟩
      rw [← closedDomain_image a ha U hgeo σ]
      exact mem_image_of_mem _ hz
    · exact isClosed_closure.preimage (extendL2 a ha U hgeo σ).continuous
  apply hsub
  rw [show Operators.physicalSpace (sectorDomain a σ) = ⊤ from
    CMM07.native_core_density_container a ha U hgeo σ]
  exact Submodule.mem_top

theorem carrier_le_extend_range :
    flatCarrier a σ ≤ (extendL2 a ha U hgeo σ).range := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    rw [← closedDomain_image a ha U hgeo σ] at hu
    obtain ⟨z, _, rfl⟩ := hu
    exact ⟨Operators.scalar z, rfl⟩
  · exact (extendIsometry a ha U hgeo σ).isometry.isClosedEmbedding.isClosed_range

def carrierEquiv : Operators.physicalSpace (sectorDomain a σ) ≃ₗᵢ[ℂ] flatCarrier a σ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        ((extendL2 a ha U hgeo σ).toLinearMap.comp
          (Operators.physicalSpace (sectorDomain a σ)).subtype).codRestrict _
            (fun f => extendL2_mem_carrier a ha U hgeo σ f)
      norm_map' := fun f => extendL2_norm a ha U hgeo σ f }
    (by
      intro f
      obtain ⟨g, hg⟩ := carrier_le_extend_range a ha U hgeo σ f.property
      have hmem : g ∈ Operators.physicalSpace (sectorDomain a σ) := by
        rw [show Operators.physicalSpace (sectorDomain a σ) = ⊤ from
          CMM07.native_core_density_container a ha U hgeo σ]
        exact Submodule.mem_top
      exact ⟨⟨g, hmem⟩, Subtype.ext hg⟩)

theorem carrierEquiv_coe (f : Operators.physicalSpace (sectorDomain a σ)) :
    (carrierEquiv a ha U hgeo σ f : Contrib.BHYP.EuclideanL2 (Direction a.q.N)) =
      extendL2 a ha U hgeo σ f := rfl

theorem scalar_domain_transport (f : Operators.physicalSpace (sectorDomain a σ)) :
    (∃ u ∈ flatDomain a σ, Operators.scalar u =
      (carrierEquiv a ha U hgeo σ f : Contrib.BHYP.EuclideanL2 (Direction a.q.N))) ↔
    ∃ z ∈ sectorDomain a σ, Operators.scalar z = (f : SectorSpace a.geometry σ) := by
  constructor
  · rintro ⟨u, hu, hs⟩
    rw [← closedDomain_image a ha U hgeo σ] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    exact ⟨z, hz, (extendIsometry a ha U hgeo σ).injective hs⟩
  · rintro ⟨z, hz, hs⟩
    refine ⟨Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) z, ?_, ?_⟩
    · rw [← closedDomain_image a ha U hgeo σ]
      exact mem_image_of_mem _ hz
    · change extendL2 a ha U hgeo σ (Operators.scalar z) = extendL2 a ha U hgeo σ f
      rw [hs]

theorem scalarForm_transport (z : SectorJet (d := 3) a.geometry σ) :
    Contrib.BHYP.scalarForm (Contrib.BHYP.euclideanLaw (Direction a.q.N))
      (WSFK.flatRates σ) (fun _ => sectorGap a.geometry σ)
      (Fix2.MAG.mapJet (extendL2 a ha U hgeo σ) z) = sectorForm a σ z := by
  unfold Contrib.BHYP.scalarForm
  change (∑ p, WSFK.flatRates σ p * ‖extendL2 a ha U hgeo σ (z (some p))‖ ^ 2) +
    (∫ x, sectorGap a.geometry σ * ‖extendL2 a ha U hgeo σ (z none) x‖ ^ 2
      ∂Contrib.BHYP.euclideanLaw (Direction a.q.N)) = _
  rw [integral_const_mul, WSFK01.integral_norm_sq]
  simp_rw [extendL2_norm]
  rw [Fintype.sum_prod_type]
  unfold sectorForm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  rfl

end SFLean.Full.W.RESID310
