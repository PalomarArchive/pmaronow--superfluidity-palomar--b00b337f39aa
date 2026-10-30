module

public import SFLean.Full.Routes.Fix.Recombinations
public import SFLean.Full.Routes.Fix.SegmentGeometry
public import SFLean.Full.Routes.Fix.Reuse.RTW104.Endpoints
public import SFLean.Full.Routes.Fix.Reuse.RTW106.Accumulation

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace SFLean.Full.Routes.Fix

theorem length_four_dropLast (W : Fin 4 → List Vertex) :
    ((List.finRange 4).flatMap fun b => (W b).dropLast).length =
      ∑ b : Fin 4, (W b).dropLast.length := by
  have hfin : List.finRange 4 = [0, 1, 2, 3] := by decide
  simp [hfin, Fin.sum_univ_succ]

theorem areaCost_v2 : AreaCostDerivationStatementV2 := by
  intro hend hpath hsingle H hH x B ω hp
  let S := areaSegment H x ω
  let T := fun b => detour B (S b)
  have hS : ∀ b, cells (S b) ⊆ cells (polygon H x ω) :=
    fun b => Reuse.RTW104.areaSegment_cells_subset H (by omega) x ω b
  have hc : ∀ b, (T b).length ≤ (S b).length + 26 * Reuse.RTW106.componentCost B (S b) ∧
      |arcArea (T b) - arcArea (S b)| ≤ 64 * Reuse.RTW106.componentCost B (S b) := by
    intro b
    exact Reuse.RTW106.areaSegment_detour_cost_bound hsingle H hH x B ω hp b
      (fun t ht k ks hk => hpath H hH x B ω hp b t ht.le k ks hk)
  have hh := fun b => (Reuse.RTW104.areaSegment_endpoints H x ω b).1
  have ht := fun b => (Reuse.RTW104.areaSegment_endpoints H x ω b).2
  have vh : ∀ b, (T b).head? = some (anchor H x ω b) :=
    fun b => (hend H hH x B ω hp b).2.1.trans (hh b)
  have vt : ∀ b, (T b).getLast? = some (anchor H x ω (b+1)) :=
    fun b => (hend H hH x B ω hp b).2.2.1.trans (ht b)
  constructor
  · have hc' : ∀ b, (T b).dropLast.length ≤ (S b).dropLast.length +
        26 * Reuse.RTW106.componentCost B (S b) := by
      intro b
      have hn : 0 < (S b).length := List.length_pos_of_ne_nil
        (by
          intro he
          have h := hh b
          change (S b).head? = some (anchor H x ω b) at h
          rw [he] at h
          contradiction)
      have hl := (hc b).1
      simp only [List.length_dropLast]
      omega
    have hsum := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin 4))) => hc' b
    have hcost := Reuse.RTW106.four_component_costs_le B (polygon H x ω) S hS
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    change ((List.finRange 4).flatMap fun b => (T b).dropLast).length ≤
      ((List.finRange 4).flatMap fun b => (S b).dropLast).length + _
    rw [length_four_dropLast, length_four_dropLast]
    change (∑ b : Fin 4, (T b).dropLast.length) ≤
      (∑ b : Fin 4, (S b).dropLast.length) + 104 * Reuse.RTW106.componentCost B (polygon H x ω)
    omega
  · have hnom := Reuse.RTW104.area_four_family S (anchor H x ω) hh ht
    have hcor := Reuse.RTW104.area_four_family T (anchor H x ω) vh vt
    have herror := Reuse.RTW106.four_area_errors_le B (polygon H x ω) S T hS
      (fun b => (hc b).2)
    change |area ((List.finRange 4).flatMap fun b => (T b).dropLast) -
      area ((List.finRange 4).flatMap fun b => (S b).dropLast)| ≤ _
    rw [hcor, hnom]
    exact herror

theorem areaAccumulation_v2 : AreaAccumulationStatementV2 := by
  intro hclosure hnominal hcost
  exact Reuse.RTW106.accumulation_from_total_bounds hclosure hnominal
    (fun H hH x B ω hp => (hcost H hH x B ω hp).1)
    (fun H hH x B ω hp => (hcost H hH x B ω hp).2)

theorem areaBoundsFromSplits_v2 (hclosure : AreaClosureStatement)
    (hnominal : AreaNominalAreaStatement) (hend : AreaDetourTerminationStatement)
    (hsuffix : AreaSuffixInvariantStatement) (hshell : ShellPathStatement)
    (hspan : ComponentSpanStatement) (hiso : AreaIsoperimetricStatement) :
    AreaCorrectedLengthStatement ∧ AreaCorrectedAreaStatement := by
  have hremoved := areaRemovedArc_v2 hsuffix hspan areaSegmentLevelCap_v2 areaSegmentBetween_v2
  have hsingle := Reuse.RTW105.SingleSpliceDerivationStatement_holds hremoved hshell hiso hsuffix
  exact areaAccumulation_v2 hclosure hnominal
    (areaCost_v2 hend (areaSplicePath_v2 hshell hsuffix) hsingle)

end SFLean.Full.Routes.Fix
