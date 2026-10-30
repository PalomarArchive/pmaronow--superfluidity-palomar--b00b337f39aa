module

public import SFLean.Full.Contrib.CCAL.Model
public import SFLean.Full.Contrib.SUPC.Measurability

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.CCAL
open SFLean.Full.Contrib.CCAL
open SFLean.Full.Contrib
open SFLean.Full.Challenge.V2.Stiffness
open Paths
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem point_measurePreserving :
    MeasurePreserving pointEquiv euclideanLaw euclideanLebesgue := by
  simpa only [pointEquiv, PiLp.coe_symm_continuousLinearEquiv, euclideanLaw, realLaw,
    OrthonormalBasis.addHaar_eq_volume, euclideanLebesgue, volume_pi] using
    PiLp.volume_preserving_toLp (Fin 3)

theorem ConfigurationLawStatement_holds : CCAL.ConfigurationLawStatement := by
  intro U j
  let : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  let : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  exact measurePreserving_pi _ _ (fun _ => point_measurePreserving)

theorem energy_size (q : SUPC.Job) (hq : SUPC.ShapeRange q) :
    size (energyParameters q).geometry = SFLean.Full.Thermal.Slab.physicalVolume (SUPC.native q).geometry := by
  change (euclideanLaw (pointEquiv ⁻¹' SUPC.region q)).toReal = _
  rw [point_measurePreserving.measure_preimage (SUPC.region_open q hq).measurableSet.nullMeasurableSet]
  rfl

theorem energy_density (q : SUPC.Job) (hq : SUPC.ShapeRange q) :
    density (energyParameters q) = SUPC.density q := by
  unfold density SUPC.density SFLean.Full.Thermal.Slab.density
  rw [energy_size q hq]
  rfl

theorem energy_geometry_valid (q : SUPC.Job) (hq : SUPC.ShapeRange q) :
    geometryValid (energyParameters q).geometry := by
  let : Measure.IsAddHaarMeasure euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  have hopen : IsOpen (CCAL.region q) := (SUPC.region_open q hq).preimage pointEquiv.continuous
  have hb : Bornology.IsBounded (CCAL.region q) := by
    have hh := pointEquiv.symm.toContinuousLinearMap.lipschitzWith.isBounded_image (SUPC.region_bounded q hq)
    convert hh using 1
    ext x
    change pointEquiv x ∈ SUPC.region q ↔ ∃ y ∈ SUPC.region q, pointEquiv.symm y = x
    constructor
    · intro hx; exact ⟨pointEquiv x, hx, pointEquiv.symm_apply_apply x⟩
    · rintro ⟨y, hy, he⟩; rw [← he]; simpa using hy
  have hn : (CCAL.region q).Nonempty := by
    obtain ⟨x, hx⟩ := SUPC.region_nonempty q hq
    exact ⟨pointEquiv.symm x, by simpa [CCAL.region] using hx⟩
  have hm : euclideanLaw (CCAL.region q) = euclideanLebesgue (SUPC.region q) :=
    point_measurePreserving.measure_preimage (SUPC.region_open q hq).measurableSet.nullMeasurableSet
  refine ⟨⟨hopen, hb, hn, ?_, ?_⟩, ?_⟩
  · rw [hm]
    exact (SUPC.region_open q hq).measure_pos euclideanLebesgue (SUPC.region_nonempty q hq) |>.ne'
  · rw [hm]
    exact (SUPC.region_bounded q hq).measure_lt_top.ne
  · rw [energy_size q hq]
    exact SUPC.volume_pos q hq

theorem energy_parameters_valid (s : SpatialData) (hs : SUPT.BaseSpatial s)
    (D : ℝ) (q : SUPC.Job) (hq : SUPC.InRange s D q) : parametersValid (energyParameters q) := by
  apply parametersValid_of_geometry _ (energy_geometry_valid q hq.1) hq.2.1
  · change 0 < q.alpha
    linarith [hs.1.1, hq.2.2.1]
  · exact q.T.property

theorem sites_valid (q : SUPC.Job) (A : Finset Site) : sitesValid (energyParameters q).geometry A :=
  fun _ _ => trivial

theorem sites_interior (q : SUPC.Job) (A : Finset Site) (hA : SUPC.sites q A) :
    interiorSites (energyParameters q).geometry A := by
  refine ⟨sites_valid q A, ?_⟩
  intro v hv x hx
  apply SUPC.interior_closedBall q v (hA v hv)
  have hsum : ∑ c : Fin 3, (x c - (v c : ℝ))^2 ≤ 3*(1/2:ℝ)^2 := by
    calc
      _ ≤ ∑ _c : Fin 3, (1/2:ℝ)^2 := Finset.sum_le_sum fun c _ =>
        by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hx c)
      _ = _ := by norm_num
  rw [Metric.mem_closedBall, dist_comm, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  simpa only [pointEquiv, PiLp.coe_symm_continuousLinearEquiv,
    PiLp.toLp_apply, integerVector, Real.dist_eq, sq_abs, sub_sq_comm] using hsum.trans (by norm_num : 3*(1/2:ℝ)^2 ≤ 12^2)

theorem OpenGeometryStatement_holds : CCAL.OpenGeometryStatement := by
  intro q hq
  exact ⟨energy_geometry_valid q hq, energy_size q hq⟩

theorem InteriorGeometryStatement_holds : CCAL.InteriorGeometryStatement := by
  intro q hq A hA
  refine ⟨sites_interior q A hA, ?_⟩
  rw [energy_size q hq]
  exact SUPC.interior_card_le_volume q hq A hA

theorem ShapeOrbitalStatement_holds : CCAL.ShapeOrbitalStatement := by
  intro hnormalize q hq
  obtain ⟨g, hg, he⟩ := SUPC.shapeScale_orbital q hq
  obtain ⟨w, _, hw, hb, hc⟩ := hnormalize (SUPC.region q) g (SUPC.region_open q hq)
    (SUPC.region_bounded q hq) (SUPC.region_nonempty q hq) hg he
  exact ⟨w, hw, hb, hc⟩

end SFLean.Full.W.CCAL
