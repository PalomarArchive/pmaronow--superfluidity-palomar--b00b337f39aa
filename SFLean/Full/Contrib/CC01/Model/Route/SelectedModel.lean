module

public import SFLean.Full.Contrib.CC01.Model.Route.SelectedMoment
public import SFLean.Full.Contrib.CC01.Model.Concrete.Solution
public import SFLean.Full.Contrib.CC01.Model.Row.Single
public import SFLean.Full.Contrib.CC01.Model.Row.Rate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI

def SelectedMarkedAt (d : Context) : Prop := ∃ W : MarkedSlab d.count,
  markedPhysical W d.container (latticeLength d.scale) (d.alpha/d.D) d.temperature d.duration ∧
  markedInput W d.H d.D (comparisonConstant d.choices.toGroupChoice) ∧
  markedRouteBounds W d.H ∧
  rowRegular W.sourceRows false d.duration (lowerRowMass d.choices.t.val) ∧
  rowRegular W.targetRows true d.duration (lowerRowMass d.choices.t.val) ∧
  rowIdentity W.moves W.sourceRows false ∧ rowIdentity W.moves W.targetRows true

theorem selected_marked
    (hMove : MoveProjectionStatement Concrete.F) (hSupport : MoveSupportStatement Concrete.F)
    (hRouteArea : RouteAreaStatement Concrete.F) (hRows : Concrete.RowBoundsStatement)
    (hLocal : Local.PackageStatement) (hArea : AreaRouteDictionaryStatement)
    (d : Context) (hd : d.ready) (hfull : FullAreaMomentSource d.choices.constants) :
    SelectedMarkedAt d := by
  have hProjection := coordinate_projection Concrete.F Concrete.C Concrete.coordinate
  have hBorel := Concrete.borel_coding
  have hRow := Concrete.row_coding
  have hFiber := Concrete.fiber_borel
  have hRaw := matching_from_raw Concrete.F Concrete.C Concrete.coordinate hBorel hRow
    Concrete.raw_matching
  have hDis := coordinate_disintegration Concrete.F Concrete.C Concrete.coordinate hBorel
  have hmatch := matching Concrete.F hProjection hBorel hRow hFiber hRaw.1 hRaw.2
    (coordinate_markov Concrete.F Concrete.C Concrete.coordinate) hDis.1 hDis.2
    Concrete.cell_geometry hLocal d hd
  have hana := analytic Concrete.F Concrete.cell_geometry Concrete.distant_check
    Concrete.crossed_mass Concrete.insertion Concrete.opponent hLocal d hd
  have hroute := routing_selected hLocal hArea d hd hfull
  obtain ⟨hgood, hconstruct⟩ := SFLean.Full.W.LTX074.CanonicalConstructionBridgeStatement_holds
    (base d (Concrete.F d)) hmatch hana (hRow hLocal d hd).2.2
      (surgeryConstants d.choices.toRouteChoice) d.H hroute
  have hmatch' : (model d (Concrete.F d)).MatchingLaws := hmatch
  have hana' : (model d (Concrete.F d)).AnalyticLaws := hana
  have hroute' : SFLean.SkeletonB.H5 (model d (Concrete.F d))
      (surgeryConstants d.choices.toRouteChoice) d.H := hroute
  obtain ⟨hch, hnum⟩ := surgery_numerics d hd (model d (Concrete.F d)) rfl rfl rfl rfl
  have hinput : SFLean.SkeletonB.SurgeryInput (model d (Concrete.F d))
      (surgeryConstants d.choices.toRouteChoice) d.H
      (groupBase d.spatial d.choices.toGroupChoice) (crossBase d.spatial d.choices.toGroupChoice)
      (lambda0 d.spatial d.choices.toThermalChoice) d.choices.epsilon d.choices.reconstruction :=
    ⟨hmatch', hana', Row.single_vulnerable hLocal d hd, Concrete.pair_vulnerable hLocal d hd,
      hroute', hgood, hconstruct, hnum⟩
  have hout := SFLean.Full.W.LNX050.GenericSurgeryStatement_holds (model d (Concrete.F d))
    (surgeryConstants d.choices.toRouteChoice) d.H _ _ _ _ _ hch hinput
  obtain ⟨hp, hlaw⟩ := hProjection hLocal d hd
  obtain ⟨hμ, hL2⟩ := physical_moments d hd (model d (Concrete.F d)) (Concrete.F d).project hp hlaw
  have hQ := completed_markov (model d (Concrete.F d)) hmatch'.2.2.2.2.2.2.2.2.2.2.2.1
    hconstruct hroute'.2.2.2.1
  have hmass := moves_mass (model d (Concrete.F d)) (Concrete.F d).project hp
    (Concrete.F d).moves (hMove hLocal d hd)
  obtain ⟨hareaI, hlengthI, hrouteBounds⟩ := hRouteArea hLocal hArea d hd
  have hRowKernel := Concrete.row_kernel_of_bounds hRows
  have hRowRate := Row.row_rate_of_bounds hRows
  refine ⟨marked d (Concrete.F d), ?_, ?_, hrouteBounds,
    regular_rows Concrete.F hRowKernel hLocal d hd false,
    regular_rows Concrete.F hRowKernel hLocal d hd true,
    hRowRate hLocal d hd false, hRowRate hLocal d hd true⟩
  · exact ⟨hμ, hQ, hp, hlaw, hL2,
      cuts_preserved _ _ hμ hQ (hBorel hLocal d hd).2.2.1
        (hBorel hLocal d hd).2.2.2.2.2 hout.2.2.1 hout.1.1
        (coordinate_cuts Concrete.F Concrete.C Concrete.coordinate hBorel hLocal d hd),
      hMove hLocal d hd, hmass.trans (accepted_mass _ hμ hQ),
      hmass.le.trans (accepted_mass_le_one _ hμ hQ), hSupport hLocal d hd, hareaI, hlengthI⟩
  · refine ⟨hch, hinput, ?_, comparison_bound d hd⟩
    have hr := hd.1.1.1.1.1
    rcases hr with ⟨_, _, _, _, _, _, _, _, hacc, _, _, hbound, _⟩
    have hb : groupBase d.spatial d.choices.toGroupChoice ≤ d.choices.pmax := by
      unfold groupBase
      have htail := hd.1.1.1.2.2.1
      have hp1 := hd.1.1.1.1.1.2.2.2.2.1
      linarith
    exact (mul_le_mul_of_nonneg_left hb hacc).trans hbound

end SFLean.Full.Contrib.CC01.Model.Route
