module

public import SFLean.Full.Contrib.CC01.Model.Row.ExactReduction
public import SFLean.Full.Contrib.CC01.Model.Move.Projection
public import SFLean.Full.Contrib.CC01.Model.Route.Coding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

theorem moves_finite_of_projection (hMove : MoveProjectionStatement Concrete.F)
    (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    IsFiniteMeasure (Concrete.F d).moves := by
  let S := model d (Concrete.F d)
  obtain ⟨hp,hproj⟩ := coordinate_projection Concrete.F Concrete.C Concrete.coordinate hLocal d hd
  have hμ := (physical_moments d hd S (Concrete.F d).project hp hproj).1
  have hc := (Move.canonical_laws_of_route_coding Route.route_coding hLocal d hd).2
  have hm : 1 ≤ S.m := (d.standing hd).2.2.2.2.2.2.2.2.2.1
  have hsk : IsProbabilityMeasure S.skelLaw := by
    change IsProbabilityMeasure (Concrete.bundle d).data.seed.skelLaw
    rw [Concrete.bundle_ready d hd]
    exact SFLean.Full.W.RTW063.areaLaw_probability d.H
  have hQ := completed_markov S hm hc hsk
  have he := moves_mass S (Concrete.F d).project hp (Concrete.F d).moves (hMove hLocal d hd)
  constructor
  rw [he]
  exact (accepted_mass_le_one S hμ hQ).trans_lt ENNReal.one_lt_top

theorem move_length_integrable_of_move_laws
    (hMove : MoveProjectionStatement Concrete.F) (hSupport : MoveSupportStatement Concrete.F)
    (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    Integrable lengthReal (Concrete.F d).moves := by
  letI := moves_finite_of_projection hMove hLocal d hd
  apply Integrable.of_bound (Move.measurable_lengthReal d.count).aestronglyMeasurable (d.count : ℝ)
  filter_upwards [hSupport hLocal d hd] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (routeLength m))]
  change (routeLength m : ℝ) ≤ (d.count : ℝ)
  exact_mod_cast length_le_count m hm.1.2.1

/-- The sole row estimate left when the existing move projection and support leaves are supplied. -/
def JointDominationStatement : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ side : Bool,
    let J := Concrete.rowIntensity (Concrete.F d).moves side
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) • J ≤
      J.fst.compProd (boundedRowKernel d.duration)

theorem joint_intensity_of_move_laws_and_domination
    (hMove : MoveProjectionStatement Concrete.F) (hSupport : MoveSupportStatement Concrete.F)
    (h : JointDominationStatement) : JointIntensityStatement := by
  intro hLocal d hd side
  exact ⟨intensity_finite _ side (move_length_integrable_of_move_laws hMove hSupport hLocal d hd),
    h hLocal d hd side⟩

theorem row_bounds_of_move_laws_and_domination
    (hMove : MoveProjectionStatement Concrete.F) (hSupport : MoveSupportStatement Concrete.F)
    (h : JointDominationStatement) : Concrete.RowBoundsStatement :=
  row_bounds_of_joint (joint_intensity_of_move_laws_and_domination hMove hSupport h)

theorem joint_domination_of_row_bounds (h : Concrete.RowBoundsStatement) : JointDominationStatement :=
  fun hLocal d hd side => (joint_of_row_bounds h hLocal d hd side).2

theorem row_bounds_iff_joint_domination
    (hMove : MoveProjectionStatement Concrete.F) (hSupport : MoveSupportStatement Concrete.F) :
    Concrete.RowBoundsStatement ↔ JointDominationStatement :=
  ⟨joint_domination_of_row_bounds, row_bounds_of_move_laws_and_domination hMove hSupport⟩

end SFLean.Full.Contrib.CC01.Model.Row
