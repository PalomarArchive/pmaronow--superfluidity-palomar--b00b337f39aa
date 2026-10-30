module

public import SFLean.Full.Contrib.WSFK01.Core
public import SFLean.W.SDX016.Regularity

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.WSFK01
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT
open SFLean.Full.W.WSFK

variable {N C : ℕ} {L : Length} (B : ColorGeometry (Torus L) N C)
  (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L)) (σ : Assignment N C)

abbrev flatDomain := Contrib.BHYP.periodicFormDomain (Direction N) L (flatAllowed B σ)
abbrev flatCarrier := Operators.physicalSpace (flatDomain B σ)

theorem closedJetTransport
    (hcore : Fix2.MAG.mapJet (extendL2 B hgeometry σ) ''
      Fix2.SAND.sectorSmoothCore B (torusCharts L) σ =
      Contrib.BHYP.periodicSmoothJets (Direction N) L (flatAllowed B σ)) :
    Fix2.MAG.mapJet (extendL2 B hgeometry σ) ''
      closure (Fix2.SAND.sectorSmoothCore B (torusCharts L) σ) = flatDomain B σ := by
  have hinv : ∀ z ∈ Fix2.SAND.sectorSmoothCore B (torusCharts L) σ,
      Fix2.MAG.mapJet (restrictL2 B hgeometry σ)
        (Fix2.MAG.mapJet (extendL2 B hgeometry σ) z) = z := by
    intro z _
    apply PiLp.ext
    intro p
    cases p with
    | none => exact restrict_extendL2 B hgeometry σ (Operators.scalar z)
    | some p => exact restrict_extendL2 B hgeometry σ (Operators.gradient z p)
  change _ = closure _
  rw [Fix2.MAG.image_closure_of_inverse_on _ _ _
    (Fix2.MAG.continuous_mapJet _) (Fix2.MAG.continuous_mapJet _) hinv, hcore]

theorem scalar_domain_transport
    (hjet : Fix2.MAG.mapJet (extendL2 B hgeometry σ) ''
      closure (Fix2.SAND.sectorSmoothCore B (torusCharts L) σ) = flatDomain B σ)
    (D : Fix2.SAND.SectorData (d := 3) B)
    (hD : Fix2.SAND.DirichletLinked B (torusCharts L) 3 D) (f : SectorSpace B σ) :
    (∃ u ∈ flatDomain B σ, Operators.scalar u = extendL2 B hgeometry σ f) ↔
      f ∈ formDomain (D.K σ) := by
  rw [hD.2 σ |>.1 f]
  constructor
  · rintro ⟨u, hu, hs⟩
    rw [← hjet] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    refine ⟨z, hz, ?_⟩
    exact (extendIsometry B hgeometry σ).injective hs
  · rintro ⟨z, hz, hs⟩
    refine ⟨Fix2.MAG.mapJet (extendL2 B hgeometry σ) z, ?_, ?_⟩
    · rw [← hjet]
      exact ⟨z, hz, rfl⟩
    · change extendL2 B hgeometry σ (z none) = extendL2 B hgeometry σ f
      rw [hs]

theorem extendL2_mem_carrier
    (hjet : Fix2.MAG.mapJet (extendL2 B hgeometry σ) ''
      closure (Fix2.SAND.sectorSmoothCore B (torusCharts L) σ) = flatDomain B σ)
    (D : Fix2.SAND.SectorData (d := 3) B)
    (hD : Fix2.SAND.DirichletLinked B (torusCharts L) 3 D) (f : SectorSpace B σ) :
    extendL2 B hgeometry σ f ∈ flatCarrier B σ := by
  have hd : formDomain (D.K σ) ⊆
      {f | extendL2 B hgeometry σ f ∈ flatCarrier B σ} := by
    intro g hg
    obtain ⟨u, hu, hs⟩ := (scalar_domain_transport B hgeometry σ hjet D hD g).mpr hg
    change extendL2 B hgeometry σ g ∈ flatCarrier B σ
    rw [← hs]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  have hc : IsClosed {f | extendL2 B hgeometry σ f ∈ flatCarrier B σ} :=
    (Submodule.span ℂ (Operators.scalar '' flatDomain B σ)).isClosed_topologicalClosure.preimage
      (extendL2 B hgeometry σ).continuous
  apply closure_minimal hd hc
  rw [(SDX016.formDomain_dense (D.K σ)).closure_eq]
  exact mem_univ f

theorem carrier_le_extend_range
    (hjet : Fix2.MAG.mapJet (extendL2 B hgeometry σ) ''
      closure (Fix2.SAND.sectorSmoothCore B (torusCharts L) σ) = flatDomain B σ) :
    flatCarrier B σ ≤ (extendL2 B hgeometry σ).range := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    rw [← hjet] at hu
    obtain ⟨z, _, rfl⟩ := hu
    exact ⟨Operators.scalar z, rfl⟩
  · exact (extendIsometry B hgeometry σ).isometry.isClosedEmbedding.isClosed_range

def carrierIsometry
    (hjet : Fix2.MAG.mapJet (extendL2 B hgeometry σ) ''
      closure (Fix2.SAND.sectorSmoothCore B (torusCharts L) σ) = flatDomain B σ)
    (D : Fix2.SAND.SectorData (d := 3) B)
    (hD : Fix2.SAND.DirichletLinked B (torusCharts L) 3 D) :
    SectorSpace B σ →ₗᵢ[ℂ] flatCarrier B σ where
  toLinearMap := (extendL2 B hgeometry σ).toLinearMap.codRestrict _
    (extendL2_mem_carrier B hgeometry σ hjet D hD)
  norm_map' := extendL2_norm B hgeometry σ

def carrierEquiv
    (hjet : Fix2.MAG.mapJet (extendL2 B hgeometry σ) ''
      closure (Fix2.SAND.sectorSmoothCore B (torusCharts L) σ) = flatDomain B σ)
    (D : Fix2.SAND.SectorData (d := 3) B)
    (hD : Fix2.SAND.DirichletLinked B (torusCharts L) 3 D) :
    SectorSpace B σ ≃ₗᵢ[ℂ] flatCarrier B σ :=
  LinearIsometryEquiv.ofSurjective (carrierIsometry B hgeometry σ hjet D hD) (by
    intro f
    obtain ⟨g, hg⟩ := carrier_le_extend_range B hgeometry σ hjet f.property
    exact ⟨g, Subtype.ext hg⟩)

theorem carrierEquiv_coe
    (hjet : Fix2.MAG.mapJet (extendL2 B hgeometry σ) ''
      closure (Fix2.SAND.sectorSmoothCore B (torusCharts L) σ) = flatDomain B σ)
    (D : Fix2.SAND.SectorData (d := 3) B)
    (hD : Fix2.SAND.DirichletLinked B (torusCharts L) 3 D) (f : SectorSpace B σ) :
    (carrierEquiv B hgeometry σ hjet D hD f : Contrib.BHYP.PeriodicL2 (Direction N) L) =
      extendL2 B hgeometry σ f := rfl

end SFLean.Full.W.WSFK01
