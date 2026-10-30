module

public import SFLean.Full.Contrib.CC01.Model.Move.RefreshSupport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem physical_support : PhysicalSupportStatement := by
  intro hLocal d hd
  let hs := d.standing hd
  let e := stateEquiv d.parameters hs
  let S := seed d hs e
  have hc := (canonical_seed_laws hLocal d hd).2
  have hm : ∀ a ∈ Finset.Icc 1 S.m, Measurable (refreshFamily d hs e a) :=
    refresh_measurable hLocal d hd
  have hout : ∀ᵐ m ∂moveMeasure d hs e,
      physical m ∧ hasArea (source m) ∧ hasArea (destination m) := by
    unfold moveMeasure
    apply Measure.ae_smul_measure
    apply ae_finsetSum_measure_iff.mpr
    intro a ha
    apply SFLean.Full.W.LNX034.ae_bind_of_ae _ _ (hm a ha) _
      (measurableSet_physicalArea d.count)
    filter_upwards [accepted_nullTargets hLocal d hd a ha] with z hz
    exact refreshFamily_physicalArea d hs hc a ha z.1 z.2 hz.1 hz.2
  have hout' : ∀ᵐ m ∂(readyBundle d hd).data.moves,
      physical m ∧ hasArea (source m) ∧ hasArea (destination m) := hout
  simpa only [Concrete.F,bundle_ready d hd] using hout'

theorem move_support : MoveSupportStatement Concrete.F :=
  move_support_of_physical_support refresh_measurable physical_support

theorem move_obligations : MoveProjectionStatement Concrete.F ∧
    MoveSupportStatement Concrete.F ∧ RouteAreaStatement Concrete.F :=
  ⟨move_projection,move_support,route_area⟩

end SFLean.Full.Contrib.CC01.Model.Move
