module

public import SFLean.Full.Contrib.CC01.Model.Row.SharedFiniteness
public import SFLean.Full.Contrib.CC01.Model.Row.PhysicalMixture
public import SFLean.Full.Contrib.CC01.Model.Move.RefreshBorel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

theorem refresh_measurable : Move.RefreshMeasurableStatement := Move.refresh_measurable

theorem outer_finite : OuterFiniteStatement :=
  outer_finite_of_refresh_measurable refresh_measurable

theorem row_rate : RowRateStatement Concrete.F := row_rate_of_finite outer_finite

theorem concrete_intensity_finite (hLocal : Local.PackageStatement) (d : Context)
    (hd : d.ready) (side : Bool) :
    IsFiniteMeasure (Concrete.rowIntensity (Concrete.F d).moves side) := by
  let hs := d.standing hd
  let e := Concrete.stateEquiv d.parameters hs
  have hl := move_length_integrable d hd e (refresh_measurable hLocal d hd)
  have hj := intensity_finite _ side hl
  rw [Concrete.F, Concrete.bundle_ready d hd]
  exact hj

theorem joint_intensity_of_domination (h : JointDominationStatement) : JointIntensityStatement :=
  fun hLocal d hd side => ⟨concrete_intensity_finite hLocal d hd side, h hLocal d hd side⟩

theorem row_bounds_of_joint_domination (h : JointDominationStatement) : Concrete.RowBoundsStatement :=
  row_bounds_of_joint (joint_intensity_of_domination h)

theorem row_bounds_iff_joint_domination_current :
    Concrete.RowBoundsStatement ↔ JointDominationStatement :=
  ⟨joint_domination_of_row_bounds, row_bounds_of_joint_domination⟩

theorem endpoint_bounds_iff_row_bounds : EndpointBoundsStatement ↔ Concrete.RowBoundsStatement :=
  ⟨row_bounds_of_finite_and_endpoints outer_finite,
    fun h => endpoint_bounds_of_joint (joint_of_row_bounds h)⟩

end SFLean.Full.Contrib.CC01.Model.Row
