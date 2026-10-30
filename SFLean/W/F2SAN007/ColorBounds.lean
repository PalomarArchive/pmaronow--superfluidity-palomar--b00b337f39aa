module

public import SFLean.W.F2SAN007.PathGeometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace SFLean.Full.W.F2SAN007

open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3)

section Walls

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {N C : ℕ}
variable (B : ColorGeometry X N C)

theorem originalAllowed_isOpen (hU : IsOpen B.originalRegion)
    (hpair : IsOpen {xy : X × X | B.pairAllowed xy.1 xy.2}) :
    IsOpen (originalAllowed B) := by
  simp only [originalAllowed, ofPred_and, ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => hU.preimage (continuous_apply i)).inter ?_
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  exact hpair.preimage (show Continuous (fun x : Configuration X N => (x i, x j)) from
    (continuous_apply i).prodMk (continuous_apply j))

theorem colorAllowed_isOpen (hU : IsOpen B.originalRegion)
    (hregion : ∀ n, IsOpen (B.region n))
    (hpair : IsOpen {xy : X × X | B.pairAllowed xy.1 xy.2}) (σ : Assignment N C) :
    IsOpen (colorAllowed B σ) := by
  simp only [colorAllowed, ofPred_and, ofPred_forall]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      hU.preimage (continuous_apply i)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ =>
      hpair.preimage (show Continuous (fun x : Configuration X N => (x i, x j)) from
        (continuous_apply i).prodMk (continuous_apply j))
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun n =>
      isOpen_iInter_of_finite fun _ => (hregion n).preimage (continuous_apply i)

end Walls

theorem pathGeometry_weight_nonneg (P : PathJob) (hP : P.Valid)
    (n : Fin (P.nstar + 1)) : 0 ≤ P.geometry.weight n := by
  rcases hP with ⟨hk, hq, _ha, _hs, _hfloor, _hA, _hlattice, hlam, _hpartition⟩
  have hC := hk.1
  have ht := hq.2.2.2.2.2.2.1
  have hρ : 0 < SFLean.Full.Thermal.Slab.density P.q :=
    lt_trans (by norm_num) hq.2.2.2.1
  have hirregular := hk.2.2.2 P.q.t ht
  have hepsilon : 0 ≤ SFLean.Full.Thermal.Slab.epsilon P.constants P.q P.event := by
    cases P.event <;> simp only [SFLean.Full.Thermal.Slab.epsilon] <;> positivity
  change 0 ≤ SFLean.Full.Thermal.Slab.eta P.constants P.q P.event P.lam n
  unfold SFLean.Full.Thermal.Slab.eta SFLean.Full.Thermal.Slab.ell
    SFLean.Full.Thermal.Slab.markFactor SFLean.Full.Thermal.Slab.rareFactor
  positivity

theorem pathColorBounds_container (P : PathJob) (U : Set R3)
    (hgeometry : P.q.geometry = .container U) (hP : P.Valid) : ColorBounds P.geometry := by
  have hgeo := pathGeometricRealization_container P U hgeometry hP
  obtain ⟨_hm, _hr, _hc, _hi, _hj, _hl, _hf, _hlaw, hU, hregion, hpair, _hb⟩ := hgeo
  have hA := hP.2.2.2.2.2.1
  have hdist : Continuous (Slab.distanceTo (.container U) P.sites) := by
    have heq : Slab.distanceTo (.container U) P.sites =
        fun x => Metric.infDist x (Slab.center '' (P.sites : Set Slab.Site)) :=
      funext (container_distanceTo_eq_infDist U P.sites hA)
    rw [heq]
    exact Metric.continuous_infDist_pt _
  refine ⟨pathGeometry_weight_nonneg P hP, ?_, ?_, ?_,
    (originalAllowed_isOpen P.geometry hU hpair).measurableSet,
    fun σ => (colorAllowed_isOpen P.geometry hU hregion hpair σ).measurableSet⟩
  · intro n
    change Measurable (SFLean.Full.Thermal.Slab.cutoff P.q.geometry P.sites n)
    rw [hgeometry]
    exact (continuous_const.max (continuous_const.min (continuous_const.sub hdist))).measurable
  · intro n
    refine ⟨1, fun x => ?_⟩
    change |max 0 (min 1 (_ - _))| ≤ (1 : ℝ)
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · intro n x hx
    change SFLean.Full.Thermal.Slab.cutoff P.q.geometry P.sites n x = 0
    change ¬Slab.distanceTo P.q.geometry P.sites x < 32 * ((n : ℝ) + 1) + 2 at hx
    apply max_eq_left
    apply (min_le_right _ _).trans
    linarith [le_of_not_gt hx]

/-- This adapter discharges the geometric inputs in the Euclidean branch. -/
theorem container_construction_of_identification (P : PathJob) (U : Set R3)
    (hgeometry : P.q.geometry = .container U)
    (hconstruction : SectorHamiltonianIdentificationStatementV2 P.geometry (pathCharts P) 3)
    (hP : P.Valid) :
    ∃ D : SectorData (d := 3) P.geometry, PathDirichletLinked P D.K := by
  obtain ⟨D, hD⟩ := hconstruction (pathGeometricRealization_container P U hgeometry hP)
    (pathColorBounds_container P U hgeometry hP) (by norm_num)
  exact ⟨D, hD.1, D.grad, hD.2⟩

end SFLean.Full.W.F2SAN007
