module

public import SFLean.W.RESID5.LocalChart
public import SFLean.W.RESID311.Coordinates
public import SFLean.W.AMM18.Geometry
public import SFLean.W.WSFK.Law

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID414S
open SFLean.Full.Contrib
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich

def pointRepresentative (a : AMM.Application) : Torus (SUPT.length a.q) → R3 :=
  (SUPT.torusCharts (SUPT.length a.q)).representative

def quotientGeometry (a : AMM.Application) :
    ColorGeometry (Torus (SUPT.length a.q)) a.q.N (a.nstar + 1) where
  law := Operators.torusLaw a.q.N (SUPT.length a.q)
  originalRegion := pointRepresentative a ⁻¹' a.pathJob.geometry.originalRegion
  pairAllowed x y := a.pathJob.geometry.pairAllowed
    (pointRepresentative a x) (pointRepresentative a y)
  region n := pointRepresentative a ⁻¹' a.pathJob.geometry.region n
  cutoff n := a.pathJob.geometry.cutoff n ∘ pointRepresentative a
  weight := a.pathJob.geometry.weight
  gap := a.pathJob.geometry.gap

theorem quotient_allowed (a : AMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    colorAllowed (quotientGeometry a) σ =
      representative a.q.N (SUPT.length a.q) ⁻¹'
        colorAllowed a.pathJob.geometry σ := by
  rfl

theorem quotient_gap (a : AMM.Application)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    sectorGap (quotientGeometry a) σ = sectorGap a.pathJob.geometry σ := rfl

theorem point_project (a : AMM.Application) (x : R3) :
    pointRepresentative a (Defs.Paths.project (SUPT.length a.q) x) =
      Thermal.Slab.canonical (SUPT.native a.q).geometry x := rfl

theorem quotient_original_open (a : AMM.Application) :
    IsOpen (quotientGeometry a).originalRegion := by
  change IsOpen (pointRepresentative a ⁻¹'
    Thermal.Slab.physicalRegion (.torus (SUPT.length a.q)))
  simpa only [Thermal.Slab.physicalRegion, preimage_univ] using
    (isOpen_univ : IsOpen (univ : Set (Torus (SUPT.length a.q))))

theorem quotient_region_open (a : AMM.Application) (n : Fin (a.nstar + 1)) :
    IsOpen ((quotientGeometry a).region n) := by
  have hlocal := RESID5.LabelledLocalChartStatement_holds a.q
  have hsurj : Function.Surjective (Defs.Paths.project (SUPT.length a.q)) := by
    intro x
    exact ⟨pointRepresentative a x, by
      ext c
      exact AddCircle.coe_equivIco⟩
  have hquot := hlocal.isOpenMap.isQuotientMap hlocal.continuous hsurj
  apply hquot.isOpen_preimage.mp
  have heq : Defs.Paths.project (SUPT.length a.q) ⁻¹'
      (quotientGeometry a).region n = a.pathJob.geometry.region n := by
    ext x
    change Thermal.Slab.canonical (SUPT.native a.q).geometry x ∈
      Thermal.Slab.neighborhood (SUPT.native a.q).geometry (AMM.sites a.q a.A) n ↔ _
    exact F2SAN005.neighborhood_canonical _ _ _ _
  change IsOpen (Defs.Paths.project (SUPT.length a.q) ⁻¹' (quotientGeometry a).region n)
  rw [heq]
  exact F2SAN005.neighborhood_open _ _ _

theorem quotient_pair_open (a : AMM.Application) :
    IsOpen {xy : Torus (SUPT.length a.q) × Torus (SUPT.length a.q) |
      (quotientGeometry a).pairAllowed xy.1 xy.2} := by
  change IsOpen {xy : Torus (SUPT.length a.q) × Torus (SUPT.length a.q) |
    Thermal.Slab.radius (SUPT.native a.q) <
      torusDistance (SUPT.length a.q)
        (Defs.Paths.project (SUPT.length a.q) (pointRepresentative a xy.1))
        (Defs.Paths.project (SUPT.length a.q) (pointRepresentative a xy.2))}
  have hrep (x : Torus (SUPT.length a.q)) :
      Defs.Paths.project (SUPT.length a.q) (pointRepresentative a x) = x := by
    ext c
    exact AddCircle.coe_equivIco
  simp_rw [hrep]
  apply isOpen_lt continuous_const
  unfold torusDistance
  fun_prop

theorem quotient_geometric (a : AMM.Application) :
    Fix2.SAND.GeometricRealization (quotientGeometry a)
      (SUPT.torusCharts (SUPT.length a.q)) := by
  have h := RESID409.labelled_geometric_realization
    RESID5.LabelledLocalChartStatement_holds a.q a.q.N
  have hlaw' := WSFK.sector_ambientLaw _ h
  rcases h with ⟨hp, hr, hc, hrep, hproj, hlocal, hdeck, hlaw, _, _, _, _⟩
  refine ⟨hp, hr, hc, hrep, hproj, hlocal, hdeck, ?_,
    quotient_original_open a, quotient_region_open a, quotient_pair_open a, ?_⟩
  · exact hlaw'.symm.trans hlaw
  · let : Fact (0 < (SUPT.length a.q).val) := ⟨(SUPT.length a.q).property⟩
    exact isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)

theorem quotient_bounds (a : AMM.Application) (ha : a.Valid) :
    ColorBounds (quotientGeometry a) := by
  obtain ⟨hw, hm, hb, hs, ho, hc⟩ := AMM18.geometry_colorBounds a.pathJob ha.2.2
  have hr : Measurable (pointRepresentative a) := (quotient_geometric a).2.1
  refine ⟨hw, fun n => (hm n).comp hr, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨M, hM⟩ := hb n
    exact ⟨M, fun x => hM (pointRepresentative a x)⟩
  · intro n x hx
    exact hs n (pointRepresentative a x) hx
  · exact (F2SAN007.originalAllowed_isOpen (quotientGeometry a)
      (quotient_original_open a) (quotient_pair_open a)).measurableSet
  · intro σ
    exact (F2SAN007.colorAllowed_isOpen (quotientGeometry a)
      (quotient_original_open a) (quotient_region_open a) (quotient_pair_open a) σ).measurableSet

end SFLean.Full.W.RESID414S
