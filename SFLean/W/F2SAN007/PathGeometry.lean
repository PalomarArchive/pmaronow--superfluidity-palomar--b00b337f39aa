module

public import SFLean.Full.Fix2.SAND.Paths
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace SFLean.Full.W.F2SAN007

open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3)
namespace Slab
export SFLean.Full.Thermal.Slab
  (Geometry Site center distance distanceTo neighborhood canonical physicalRegion positionLaw)
end Slab

theorem container_distanceTo_eq_infDist (U : Set R3) (A : Finset Slab.Site)
    (hA : A.Nonempty) (x : R3) :
    Slab.distanceTo (.container U) A x = Metric.infDist x (Slab.center '' (A : Set Slab.Site)) := by
  have hne : (Slab.center '' (A : Set Slab.Site)).Nonempty :=
    hA.to_set.image Slab.center
  have hset : {a : ℝ | ∃ v ∈ A, a = Slab.distance (.container U) x (Slab.center v)} =
      (dist x ·) '' (Slab.center '' (A : Set Slab.Site)) := by
    ext a
    simp only [Slab.distance, dist_eq_norm, mem_ofPred_eq, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Slab.center v, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
  unfold Slab.distanceTo
  rw [hset]
  exact (Metric.isGLB_infDist hne).csInf_eq (hne.image _)

theorem container_neighborhood_eq_thickening (U : Set R3) (A : Finset Slab.Site)
    (hA : A.Nonempty) (n : ℕ) :
    Slab.neighborhood (.container U) A n =
      Metric.thickening (32 * ((n : ℝ) + 1) + 2) (Slab.center '' (A : Set Slab.Site)) := by
  ext x
  rw [Metric.mem_thickening_iff_infDist_lt (hA.to_set.image Slab.center)]
  change Slab.distanceTo (.container U) A x < 32 * ((n : ℝ) + 1) + 2 ↔ _
  rw [container_distanceTo_eq_infDist U A hA]

theorem container_neighborhood_isOpen (U : Set R3) (A : Finset Slab.Site)
    (hA : A.Nonempty) (n : ℕ) : IsOpen (Slab.neighborhood (.container U) A n) := by
  rw [container_neighborhood_eq_thickening U A hA]
  exact Metric.isOpen_thickening

theorem container_neighborhood_isBounded (U : Set R3) (A : Finset Slab.Site)
    (hA : A.Nonempty) (n : ℕ) : Bornology.IsBounded (Slab.neighborhood (.container U) A n) := by
  rw [container_neighborhood_eq_thickening U A hA]
  exact (A.finite_toSet.image Slab.center).isBounded.thickening

def euclideanCharts : FlatCharts R3 3 where
  project := id
  representative := id
  cell := univ

theorem pathCharts_container (P : PathJob) (U : Set R3)
    (hgeometry : P.q.geometry = .container U) : pathCharts P = euclideanCharts := by
  unfold pathCharts
  rw [hgeometry]
  rfl

theorem pathGeometricRealization_container (P : PathJob) (U : Set R3)
    (hgeometry : P.q.geometry = .container U) (hP : P.Valid) :
    GeometricRealization P.geometry (pathCharts P) := by
  rcases hP with ⟨_hk, hq, _ha, _hs, _hfloor, hA, _hlattice, _hlam, _hpartition⟩
  have hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty := by
    simpa only [hgeometry, SFLean.Full.Thermal.Slab.geometricRanges] using hq.1
  rw [pathCharts_container P U hgeometry]
  dsimp only [GeometricRealization, euclideanCharts, PathJob.geometry]
  simp only [hgeometry, Slab.positionLaw, Slab.physicalRegion, Slab.distance]
  refine ⟨measurable_id, measurable_id, MeasurableSet.univ,
    fun x => ⟨mem_univ x, rfl⟩, fun _ _ => rfl,
    (Homeomorph.refl R3).isLocalHomeomorph, ?_, ?_, hU.1, ?_, ?_, ?_⟩
  · intro u v huv
    refine ⟨IsometryEquiv.refl R3, ?_, fun _ => rfl⟩
    exact huv
  · simp only [Measure.restrict_univ, id_eq]
    change SFLean.Full.Defs.Paths.configurationLebesgue P.q.N =
      (Measure.pi (fun _ : Fin P.q.N => flatLaw 3)).map id
    rw [Measure.map_id]
    rfl
  · intro n
    exact container_neighborhood_isOpen U P.sites hA n
  · exact isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm
  · exact (hU.2.1.union (Bornology.isBounded_iUnion.mpr fun n : Fin (P.nstar + 1) =>
      container_neighborhood_isBounded U P.sites hA n)).isCompact_closure

theorem canonical_torus_nonneg (L : SFLean.Full.Defs.Paths.Length) (x : R3) (c : Fin 3) :
    0 ≤ Slab.canonical (.torus L) x c :=
  (QuotientAddGroup.equivIcoMod L.property 0 ((x c : ℝ) : AddCircle L.val)).property.1

/-- The raw representative projection has no right inverse on all of Euclidean space. -/
theorem pathCharts_torus_not_geometric (P : PathJob) (L : SFLean.Full.Defs.Paths.Length)
    (hgeometry : P.q.geometry = .torus L) :
    ¬GeometricRealization P.geometry (pathCharts P) := by
  intro h
  let x : R3 := WithLp.toLp 2 (fun _ => (-1 : ℝ))
  have hx := (h.2.2.2.1 x).2
  change Slab.canonical P.q.geometry x = x at hx
  rw [hgeometry] at hx
  have hn := canonical_torus_nonneg L x 0
  rw [hx] at hn
  change 0 ≤ (-1 : ℝ) at hn
  norm_num at hn

end SFLean.Full.W.F2SAN007
