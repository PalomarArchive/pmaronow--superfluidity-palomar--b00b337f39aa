module

public import SFLean.Full.Contrib.SUPC.Model
public import SFLean.Full.Challenge.V2.GeometryCorrespondence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Pointwise
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness
open Paths

theorem shapeVolume_pos (q : Job) (hq : ShapeRange q) : 0 < shapeVolume q.shape := by
  have : Measure.IsAddHaarMeasure euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  exact ENNReal.toReal_pos (hq.1.measure_pos euclideanLebesgue hq.2.1).ne'
    hq.2.2.1.measure_lt_top.ne

theorem region_open (q : Job) (hq : ShapeRange q) : IsOpen (region q) := by
  exact (Homeomorph.smul (Units.mk0 (length q).val (ne_of_gt (length q).property))).isOpenMap
    _ hq.1

theorem region_bounded (q : Job) (hq : ShapeRange q) : Bornology.IsBounded (region q) :=
  (lipschitzWith_smul (length q).val).isBounded_image hq.2.2.1

theorem region_nonempty (q : Job) (hq : ShapeRange q) : (region q).Nonempty :=
  hq.2.1.image _

theorem volume_region (q : Job) :
    SFLean.Full.Thermal.Slab.physicalVolume (native q).geometry =
      (q.K.val : ℝ)^3*shapeVolume q.shape := by
  have : Measure.IsAddHaarMeasure euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  change (euclideanLebesgue ((length q).val • q.shape)).toReal = _
  rw [Measure.addHaar_smul_of_nonneg euclideanLebesgue (length q).property.le]
  simp [shapeVolume, shapeMass, length, integerLength, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (q.K.val : ℝ)^3)]

theorem volume_pos (q : Job) (hq : ShapeRange q) :
    0 < SFLean.Full.Thermal.Slab.physicalVolume (native q).geometry := by
  rw [volume_region]
  exact mul_pos (pow_pos (by exact_mod_cast q.K.property) 3) (shapeVolume_pos q hq)

theorem density_eq (q : Job) :
    density q = (q.N : ℝ)/((q.K.val : ℝ)^3*shapeVolume q.shape) := by
  unfold density SFLean.Full.Thermal.Slab.density
  rw [volume_region]
  rfl

theorem density_pos (q : Job) (hN : 0 < q.N) (hq : ShapeRange q) : 0 < density q :=
  div_pos (by exact_mod_cast hN) (volume_pos q hq)

theorem shapeScale_ge_one (Ω : Set R3) : 1 ≤ shapeScale Ω := le_max_left _ _

theorem shape_cutoff_bound (q : Job) (hq : ShapeRange q) :
    ∃ g : R3 → ℝ, BulkCutoff q.shape g ∧
      max 1 (max (shapeVolume q.shape ^ (-(1/3) : ℝ))
        (Real.sqrt (cutoffEnergy g))) ≤ (q.K.val : ℝ) := by
  obtain ⟨g, hg, hscale⟩ :=
    SFLean.Full.Challenge.V2.GeometryCorrespondence.source_threshold_bound
      q.shape hq.1 hq.2.2.1 hq.2.1
  exact ⟨g, hg, hscale.trans hq.2.2.2⟩

theorem interior_closedBall (q : Job) (v : Fin 3 → ℤ)
    (hv : interior q.shape (length q) v) :
    Metric.closedBall (integerVector v) 12 ⊆ region q := by
  intro y hy
  by_contra hn
  have hd := hv.2 y hn
  have hb : dist y (integerVector v) ≤ 12 := hy
  rw [dist_comm] at hd
  linarith

theorem sites_subset (q : Job) (A B : Finset (Fin 3 → ℤ))
    (hAB : B ⊆ A) (hA : sites q A) : sites q B :=
  fun v hv => hA v (hAB hv)

end SFLean.Full.Contrib.SUPC
