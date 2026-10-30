module

public import SFLean.Full.Contrib.CRM.Model
public import SFLean.W.MGX077.NamedLaws

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.W.CRM
open SFLean.Full.Contrib.CRM SFLean.Full.Thermal.Energy

theorem point_preserving :
    MeasurePreserving (WithLp.toLp 2 : Point → SFLean.Full.Defs.Paths.R3)
      euclideanLaw SFLean.Full.Defs.Paths.euclideanLebesgue := by
  exact SFLean.Full.W.MGX077.coordinates_preserving.symm
    (MeasurableEquiv.toLp 2 Point).symm

theorem ConfigurationLawStatement_holds :
    SFLean.Full.Contrib.CRM.ConfigurationLawStatement := by
  intro U j
  let : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  let : SigmaFinite realLaw := by unfold realLaw; infer_instance
  let : SigmaFinite euclideanLaw := by unfold euclideanLaw; infer_instance
  exact (measurePreserving_pi _ _ (fun _ : Fin j => point_preserving)).map_eq

theorem volume_coordinates (U : Set SFLean.Full.Defs.Paths.R3) (hU : MeasurableSet U) :
    euclideanLaw (coordinates U) = SFLean.Full.Defs.Paths.euclideanLebesgue U :=
  point_preserving.measure_preimage hU.nullMeasurableSet

theorem energy_size (q : SFLean.Full.Contrib.SUPC.Job)
    (hq : SFLean.Full.Contrib.SUPC.ShapeRange q) :
    size (energyParameters q).geometry =
      SFLean.Full.Thermal.Slab.physicalVolume (SFLean.Full.Contrib.SUPC.native q).geometry := by
  exact congrArg ENNReal.toReal
    (volume_coordinates _ (SFLean.Full.Contrib.SUPC.region_open q hq).measurableSet)

theorem energy_density (q : SFLean.Full.Contrib.SUPC.Job)
    (hq : SFLean.Full.Contrib.SUPC.ShapeRange q) :
    SFLean.Full.Thermal.Energy.density (energyParameters q) =
      SFLean.Full.Contrib.SUPC.density q := by
  unfold SFLean.Full.Thermal.Energy.density SFLean.Full.Contrib.SUPC.density
    SFLean.Full.Thermal.Slab.density
  rw [energy_size q hq]
  rfl

theorem native_radius (q : SFLean.Full.Contrib.SUPC.Job)
    (hq : SFLean.Full.Contrib.SUPC.ShapeRange q) :
    SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPC.native q) =
      radius (energyParameters q) := by
  unfold SFLean.Full.Thermal.Slab.radius radius
  rw [energy_density q hq]
  rfl

theorem parameters_valid (s : SFLean.Full.Challenge.V2.Stiffness.SpatialData)
    (hs : SFLean.Full.Contrib.SUPT.BaseSpatial s) (D0 : ℝ)
    (q : SFLean.Full.Contrib.SUPC.Job) (hq : SFLean.Full.Contrib.SUPC.InRange s D0 q) :
    parametersValid (energyParameters q) := by
  have ho := SFLean.Full.Contrib.SUPC.region_open q hq.1
  have hb := SFLean.Full.Contrib.SUPC.region_bounded q hq.1
  have hn := SFLean.Full.Contrib.SUPC.region_nonempty q hq.1
  let : Measure.IsAddHaarMeasure SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  have hcoord : coordinates (SFLean.Full.Contrib.SUPC.region q) =
      WithLp.ofLp '' SFLean.Full.Contrib.SUPC.region q := by
    ext x
    change WithLp.toLp 2 x ∈ SFLean.Full.Contrib.SUPC.region q ↔
      ∃ y ∈ SFLean.Full.Contrib.SUPC.region q, WithLp.ofLp y = x
    constructor
    · intro hx; exact ⟨WithLp.toLp 2 x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  have hbound : Bornology.IsBounded (coordinates (SFLean.Full.Contrib.SUPC.region q)) := by
    rw [hcoord]
    exact (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 3 => ℝ)).isBounded_image hb
  apply parametersValid_of_geometry
  · refine ⟨⟨?_, hbound, ?_, ?_, ?_⟩, ?_⟩
    · exact ho.preimage (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous
    · rw [hcoord]
      exact hn.image _
    · rw [volume_coordinates _ ho.measurableSet]
      exact (ho.measure_pos _ hn).ne'
    · rw [volume_coordinates _ ho.measurableSet]
      exact hb.measure_lt_top.ne
    · rw [energy_size q hq.1]
      exact SFLean.Full.Contrib.SUPC.volume_pos q hq.1
  · exact hq.2.1
  · have ha : 2 ≤ s.alpha0 := hs.1.1
    change 0 < q.alpha
    linarith [hq.2.2.1]
  · exact q.T.property

theorem alpha_one (s : SFLean.Full.Challenge.V2.Stiffness.SpatialData)
    (hs : SFLean.Full.Contrib.SUPT.BaseSpatial s) (D0 : ℝ)
    (q : SFLean.Full.Contrib.SUPC.Job) (hq : SFLean.Full.Contrib.SUPC.InRange s D0 q) :
    1 ≤ q.alpha := by
  have ha : 2 ≤ s.alpha0 := hs.1.1
  linarith [hq.2.2.1]

end SFLean.Full.W.CRM
