module

public import SFLean.Full.Fix2.LNCR.Thermal
public import SFLean.Full.NCRI.Choices
public import SFLean.Full.NCRI.GroupSelection

@[expose] public section

/-! Scalar selection for the same selected spatial tuple. -/
noncomputable section
open MeasureTheory Set
namespace SFLean.Full.Fix2.LNCR
open SFLean.Full.NCRI

/-- The conditional scalar adapter also holds for an arbitrary tuple when its
thermal bound is supplied explicitly. No thermal estimate follows from ranges alone.
-/
theorem thermal_selection (s : Spatial) : ThermalSelectionStatement s := by
  intro hs hSupply hDet hInsertion rc hrc
  obtain ⟨H₀, hH₀, t₁, ht₁, hJoint⟩ := hSupply rc.p1 ⟨hrc.2.2.2.1, by
    have h1 := hrc.2.2.2.2.1
    have h2 := hrc.2.2.1
    linarith⟩
  let H := max H₀ s.ell
  have hH : 0 < H := hH₀.trans_le (le_max_left _ _)
  have hellH : s.ell ≤ H := le_max_right _ _
  obtain ⟨t₂, ht₂, hDetAt⟩ := hDet H hH
  let t := min t₁ t₂
  have ht : 0 < t := lt_min ht₁.1 ht₂.1
  have htone : t ≤ 1 := (min_le_left _ _).trans ht₁.2
  let dt : Duration := ⟨t, ht⟩
  obtain ⟨Ct, hCt, hInsert⟩ := hInsertion s hs dt htone
  obtain ⟨D₁, hD₁, hJ⟩ := hJoint t ⟨ht, min_le_left _ _⟩
  obtain ⟨D₂, hD₂, hD⟩ := hDetAt t ⟨ht, min_le_right _ _⟩
  let c : ThermalChoice := ⟨rc, H, dt, max D₁ D₂, Ct⟩
  have hell : 0 < s.ell := hs.1.2.1
  have hfrac : 0 < usefulFraction s c := by
    change 0 < 9*s.ell/(20*H)
    positivity
  have hfrac1 : usefulFraction s c ≤ 1 := by
    change 9*s.ell/(20*H) ≤ 1
    apply (div_le_one (by positivity : 0 < 20*H)).2
    linarith
  refine ⟨c, rfl, ⟨hrc, hs, hH, hellH, htone,
    hD₁.trans_le (le_max_left _ _), hCt, hfrac, hfrac1⟩, ?_⟩
  refine ⟨jointAt_mono (jointAt_Hmono hJ (le_max_left _ _)) (le_max_left _ _),
    deterministicSupply_mono hD (le_max_right _ _), ?_⟩
  intro p hp hsp htp _hDensity
  exact hInsert p hp hsp htp

def ThermalSelectionStatementV2 (s : Spatial) : Prop :=
  selectedSpatial s → DeterministicSupplyStatement s → Local.SlabInsertionStatement →
  ∀ rc : RouteChoice, routeRanges rc →
    ∃ c : ThermalChoice, c.toRouteChoice = rc ∧ thermalRanges s c ∧ thermalGuarantees s c

theorem thermal_selection_v2 (s : Spatial) : ThermalSelectionStatementV2 s := by
  intro hs
  exact thermal_selection s hs.1 hs.2

def ParameterSelectionStatementV2 (s : Spatial) : Prop :=
  selectedSpatial s → AreaRoutingStatement → Local.SlabInsertionStatement → ScaleThresholdStatement →
  DeterministicSupplyStatement s → ∃ c : Choices, prepared s c

theorem parameter_selection_v2 (s : Spatial) (hRoute : RouteSelectionStatement)
    (hGroup : GroupSelectionStatement) (hDensity : DensitySelectionStatement) :
    ParameterSelectionStatementV2 s := by
  intro hs hRouting hInsertion hScales hDet
  exact parameter_selection s hRoute (thermal_selection s) hGroup hDensity
    hs.1 hRouting hInsertion hScales hDet hs.2

end SFLean.Full.Fix2.LNCR
