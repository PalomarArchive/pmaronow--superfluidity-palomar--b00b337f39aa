module

public import SFLean.Full.Routes.Fix.Nodes
public import SFLean.Full.Routes.Fix.Reuse.RTW004.Rejection
public import SFLean.Full.Routes.Fix.Reuse.RTW016.Assembly
public import SFLean.Full.Routes.Fix.Reuse.RTW040.LargeArea
public import SFLean.Full.Routes.Fix.Reuse.RTW053.ConditionalAssembly
public import SFLean.Full.Routes.Fix.Reuse.RTW075.Splice
public import SFLean.Full.Routes.Fix.Reuse.RTW077.Reduction
public import SFLean.Full.Routes.Fix.Reuse.RTW097.ProductConditional
public import SFLean.Full.Routes.Fix.Reuse.RTW105.Result

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.Routes.Fix

theorem detourPath_v2 : DetourPathStatementV2 := by
  intro B P a b hP hc ha hb
  exact Reuse.RTW075.detour_path hP hc ha hb

theorem windingDetourTermination_v2 : WindingDetourTerminationStatementV2 := by
  intro ha he K hK B ω hp
  obtain ⟨hw, hh, ht⟩ := he K hK ω
  obtain ⟨ha, hb, hc⟩ := ha K hK B ω hp
  have hd := detourPath_v2 (project K ⁻¹' B) (windingLift K ω)
    (windingBase K ω 0) (windingEndpoint K ω)
    ⟨hw, hh, ht, Set.subset_univ _⟩ hc ha hb
  exact ⟨hd.1, hd.2.1.trans hh.symm, hd.2.2.1.trans ht.symm, hd.2.2.2⟩

theorem windingCorrected_v2 : WindingCorrectedDerivationStatementV2 := by
  intro ht he hp K hK B ω hpass
  obtain ⟨hwalk, hhead, hlast, hgood⟩ := ht K hK B ω hpass
  obtain ⟨_, hstart, hend⟩ := he K hK ω
  obtain ⟨hclosed, hhom⟩ := hp K (by omega) (windingBase K ω 0)
    (detour (project K ⁻¹' B) (windingLift K ω)) hwalk
    (hhead.trans hstart) (hlast.trans hend)
  refine ⟨hclosed, hhom, ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact hgood (List.mem_of_mem_dropLast hx)

theorem areaRemovedArc_v2 : AreaRemovedArcDerivationStatementV2 :=
  Reuse.RTW077.areaRemovedArc_of_suffix_and_segment_geometry

theorem areaSplicePath_v2 : AreaSplicePathDerivationStatementV2 := by
  intro hs hsuffix H hH x B ω hp b t ht
  dsimp only
  intro k ks hk
  have hw := Reuse.RTW105.iterate_walk hs hsuffix H hH x B ω hp b t ht
  have hc := Reuse.RTW105.iteration_component hsuffix H hH x B ω hp b t ht k ks hk
  have hend := Reuse.RTW105.splice_shell_endpoints
    ((Reuse.RTW105.openWalk_iff_chain _).mpr hw.1) hw.2.1 hw.2.2 hk hc.2.1 hc.2.2
  exact Reuse.RTW105.finite_shell_path hs hc.1
    (Reuse.RTW105.component_connected (Reuse.RTW105.bad_first hk).2.1)
    hend.2.2.2.1 hend.2.2.2.2

theorem generalDyadicDensity_v2 : GeneralDyadicDensityDerivationStatementV2 :=
  Reuse.RTW016.generalDyadicDensity_of_domination

theorem windingConditionalStep_v2 : WindingConditionalStepDerivationStatementV2 :=
  Reuse.RTW053.windingConditionalStep_of_nodes

theorem largeAreaCycle_v2 : LargeAreaCycleDerivationStatementV2 :=
  Reuse.RTW040.largeAreaCycle_from_geometry

theorem periodicIndependentPast_v2 : PeriodicIndependentPastDerivationStatementV2 :=
  Reuse.RTW097.periodicIndependentPast_of_dyadicPeriodic

theorem finiteRejection_v2 : FiniteRejectionDerivationStatementV2 :=
  Reuse.RTW004.finiteRejection_of_inputs

end SFLean.Full.Routes.Fix
