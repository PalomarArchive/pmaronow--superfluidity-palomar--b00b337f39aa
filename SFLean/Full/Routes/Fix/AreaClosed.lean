module

public import SFLean.Full.Routes.Fix.AreaCosts
public import SFLean.Full.Routes.Fix.Reuse.RTW010.MetricBounds
public import SFLean.Full.Routes.Fix.Reuse.RTW026.Isoperimetric
public import SFLean.Full.Routes.Fix.Reuse.RTW030.ShellPath
public import SFLean.Full.Routes.Fix.Reuse.RTW045.AreaClosure
public import SFLean.Full.Routes.Fix.Reuse.RTW048.NominalArea
public import SFLean.Full.Routes.Fix.Reuse.RTW076.AreaSuffixInvariant

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.Routes.Fix

theorem areaSplicePath_holds_v2 : AreaSplicePathStatementV2 :=
  areaSplicePath_v2 Reuse.RTW030.ShellPathStatement_holds
    Reuse.RTW076.AreaSuffixInvariantStatement_holds

theorem areaRemovedArc_holds_v2 : AreaRemovedArcStatement :=
  areaRemovedArc_v2 Reuse.RTW076.AreaSuffixInvariantStatement_holds Reuse.RTW010.componentSpan
    areaSegmentLevelCap_v2 areaSegmentBetween_v2

theorem areaSingleSplice_holds_v2 : AreaSingleSpliceStatement :=
  Reuse.RTW105.SingleSpliceDerivationStatement_holds areaRemovedArc_holds_v2
    Reuse.RTW030.ShellPathStatement_holds Reuse.RTW026.AreaIsoperimetricStatement_holds
    Reuse.RTW076.AreaSuffixInvariantStatement_holds

theorem areaCorrectedCost_holds_v2 : AreaCorrectedCostStatementV2 :=
  areaCost_v2 Reuse.RTW075.AreaDetourTerminationStatement_holds
    areaSplicePath_holds_v2 areaSingleSplice_holds_v2

theorem areaCorrectedBounds_holds_v2 : AreaCorrectedLengthStatement ∧ AreaCorrectedAreaStatement :=
  areaAccumulation_v2 Reuse.RTW045.AreaClosureStatement_holds
    Reuse.RTW048.AreaNominalAreaStatement_holds areaCorrectedCost_holds_v2

theorem areaCorrectedLength_holds_v2 : AreaCorrectedLengthStatement :=
  areaCorrectedBounds_holds_v2.1

theorem areaCorrectedArea_holds_v2 : AreaCorrectedAreaStatement :=
  areaCorrectedBounds_holds_v2.2

theorem areaAccumulation_original_v2 : AreaAccumulationStatement := by
  intro hend _hsuffix hsingle hnominal
  exact areaAccumulation_v2 Reuse.RTW045.AreaClosureStatement_holds hnominal
    (areaCost_v2 hend areaSplicePath_holds_v2 hsingle)

theorem areaCorrectedClosedGood_from_endpoints_v2 (hend : AreaDetourTerminationStatement) :
    AreaCorrectedClosedGoodStatement := by
  intro H hH x B ω hp
  let W := fun b => detour B (areaSegment H x ω b)
  have hw : ∀ b : Fin 4, pathIn Bᶜ (anchor H x ω b) (anchor H x ω (b+1)) (W b) := by
    intro b
    have hd := hend H hH x B ω hp b
    have he := Reuse.RTW104.areaSegment_endpoints H x ω b
    exact ⟨hd.1, hd.2.1.trans he.1, hd.2.2.1.trans he.2, hd.2.2.2⟩
  have h23 := Reuse.RTW075.path_merge (hw 2) (hw 3)
  have h123 := Reuse.RTW075.path_merge (hw 1) h23
  have h0123 := Reuse.RTW075.path_merge (hw 0) h123
  have hfin : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hlast : (W 3).dropLast ++ [anchor H x ω 0] = W 3 :=
    List.dropLast_append_getLast? _ (by simpa using (hw 3).2.2.1)
  have he : areaCorrected H x B ω ++ [anchor H x ω 0] =
      (W 0).dropLast ++ ((W 1).dropLast ++ ((W 2).dropLast ++ W 3)) := by
    change ((List.finRange 4).flatMap fun b => (W b).dropLast) ++ _ = _
    simp only [hfin, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [hlast]
  constructor
  · apply (Reuse.RTW105.closed_repeat (P := areaCorrected H x B ω)
      (a := anchor H x ω 0) ?_ ?_).1
    · rw [he]
      exact (Reuse.RTW075.openWalk_iff_chain _).mp h0123.1
    · rw [he]
      exact h0123.2.1
  · intro z hz
    apply h0123.2.2.2
    rw [← he]
    exact List.mem_append_left _ hz

theorem areaCorrectedClosedGood_holds_v2 : AreaCorrectedClosedGoodStatement :=
  areaCorrectedClosedGood_from_endpoints_v2 Reuse.RTW075.AreaDetourTerminationStatement_holds

theorem areaTotalCost_holds_v2 : AreaTotalCostStatement :=
  areaTotalCost areaCorrectedClosedGood_holds_v2 areaCorrectedLength_holds_v2 areaCorrectedArea_holds_v2

end SFLean.Full.Routes.Fix
