module

public import SFLean.Full.Contrib.SUPC.Geometry
public import SFLean.W.LNX021.CellGeometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness
open Paths

theorem interior_cell_closure (q : Job) (v : Fin 3 → ℤ)
    (hv : interior q.shape (length q) v) :
    closure (containerCell v) ⊆ region q := by
  have hball : containerCell v ⊆ Metric.closedBall (integerVector v) 12 := by
    intro x hx
    have hh := SFLean.Full.W.LNX021.cell_radius v hx
    have hs : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact Metric.mem_closedBall.mpr (hh.trans (by linarith))
  exact (closure_minimal hball Metric.isClosed_closedBall).trans (interior_closedBall q v hv)

theorem interior_card_le_volume (q : Job) (hq : ShapeRange q)
    (A : Finset (Fin 3 → ℤ)) (hA : sites q A) :
    (A.card : ℝ) ≤ SFLean.Full.Thermal.Slab.physicalVolume (native q).geometry := by
  exact SFLean.Full.W.LNX021.InteriorCountStatement_holds (region q)
    ⟨region_open q hq, region_bounded q hq, region_nonempty q hq⟩ 64 (by norm_num) A hA

theorem sites_iff_allowedSet (q : Job) (hq : ShapeRange q) (A : Finset (Fin 3 → ℤ)) :
    sites q A ↔ SFLean.Full.Thermal.Slab.allowedSet (native q).geometry 64 A := by
  have hne : (region q)ᶜ.Nonempty := by
    by_contra h
    have he : region q = univ := Set.eq_univ_of_forall fun x => by
      by_contra hx
      exact h ⟨x, hx⟩
    exact NormedSpace.unbounded_univ ℝ R3 (he ▸ region_bounded q hq)
  change (∀ v ∈ A, integerVector v ∈ region q ∧
    ∀ y ∈ (region q)ᶜ, 64 ≤ dist (integerVector v) y) ↔
    (∀ v ∈ A, integerVector v ∈ region q ∧ 64 ≤ Metric.infDist (integerVector v) (region q)ᶜ)
  simp only [Metric.le_infDist hne]

theorem volume_ge_one (q : Job) (hq : ShapeRange q) :
    1 ≤ SFLean.Full.Thermal.Slab.physicalVolume (native q).geometry := by
  have hV := shapeVolume_pos q hq
  have hs : shapeVolume q.shape ^ (-(1/3) : ℝ) ≤ (q.K.val : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hq.2.2.2
  have hc := pow_le_pow_left₀ (Real.rpow_nonneg hV.le _) hs 3
  have he : (shapeVolume q.shape ^ (-(1/3) : ℝ))^3 = (shapeVolume q.shape)⁻¹ := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hV.le]
    norm_num [Real.rpow_neg_one]
  rw [he] at hc
  have hh := mul_le_mul_of_nonneg_right hc hV.le
  rw [inv_mul_cancel₀ hV.ne'] at hh
  rwa [volume_region]

end SFLean.Full.Contrib.SUPC
