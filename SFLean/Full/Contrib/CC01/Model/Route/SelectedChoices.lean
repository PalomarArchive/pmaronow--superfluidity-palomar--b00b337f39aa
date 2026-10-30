module

public import SFLean.Full.Contrib.CC01.Model.Route.SelectedSource
public import SFLean.Full.Fix2.LNCR.Choices
public import SFLean.W.LNX018.Density

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI

theorem select_routes : ∃ c : RouteChoice,
    routeRanges c ∧ routeSource c ∧ FullAreaMomentSource c.constants := by
  obtain ⟨constants, hR, hRc, hfin, hSource, hfull⟩ := selected_source
  have hs := hSource (2^14) le_rfl ⟨fun _ => 0⟩
  obtain ⟨_, _, _, _, _, hκ, hp0, hAcc, hCh, hpenv, _⟩ := hs
  let ε := constants.κ/4
  have hε : 0 < ε := div_pos hκ (by norm_num)
  let crec := Real.log 4+constants.Cch*ε+2
  have hrec : Real.log 4+constants.Cch*ε+1 < crec := by dsimp [crec]; linarith
  have hrecpos : 0 < crec := by
    have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hprod := mul_nonneg hCh hε.le
    dsimp [crec]
    linarith
  have hcross : 0 ≤ constants.crossExponent := by
    unfold SFLean.Skeleton.RouteConstants.crossExponent SFLean.Skeleton.RouteConstants.theta
    exact mul_nonneg (le_min (by positivity) (by positivity)) hCh
  have henvrec := (hpenv (2*crec) (by positivity)).1
  have henvcross := (hpenv constants.crossExponent hcross).1
  let p := min (1/4 : ℝ) (min constants.p0
    (min (1/(2*(constants.Cacc+1)))
      (min (constants.penv (2*crec)) (constants.penv constants.crossExponent/2))))
  have hp : 0 < p := by
    dsimp [p]
    exact lt_min (by norm_num) (lt_min hp0 (lt_min (by positivity)
      (lt_min henvrec (div_pos henvcross (by norm_num)))))
  have hpquarter : p ≤ 1/4 := min_le_left _ _
  have hp0' : p ≤ constants.p0 := (min_le_right _ _).trans (min_le_left _ _)
  have hpAcc : p ≤ 1/(2*(constants.Cacc+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hprec : p ≤ constants.penv (2*crec) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hpcross : 2*p ≤ constants.penv constants.crossExponent := by
    have hh : p ≤ constants.penv constants.crossExponent/2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hAccp : constants.Cacc*p ≤ 1/2 := by
    have hd : 0 < 2*(constants.Cacc+1) := by positivity
    have hmul := (le_div_iff₀ hd).mp hpAcc
    nlinarith
  let c : RouteChoice := ⟨constants, ε, crec, p, p/4⟩
  refine ⟨c, ?_, hSource, hfull⟩
  refine ⟨hε, hp, by change p < 1/2; linarith,
    by change 0 < p/4; positivity, by change p/4 < p/2; linarith,
    hκ, le_rfl, hCh, hAcc, hrec, hp0', hAccp, hprec, hpcross, hfin, ?_, ?_⟩
  · change 123 ≤ constants.R
    omega
  · change constants.R+2 ≤ constants.Rc
    omega

theorem select_parameters (s : Spatial) (hs : SFLean.Full.Fix2.LNCR.selectedSpatial s)
    (hInsertion : Local.SlabInsertionStatement) (hScales : ScaleThresholdStatement)
    (hDet : DeterministicSupplyStatement s) :
    ∃ c : Choices, prepared s c ∧ FullAreaMomentSource c.constants := by
  obtain ⟨rc, hrc, hsource, hfull⟩ := select_routes
  obtain ⟨tc, htc, htr, htg⟩ := SFLean.Full.Fix2.LNCR.thermal_selection s hs.1 hs.2
    hDet hInsertion rc hrc
  obtain ⟨gc, hgc, hgr⟩ := group_selection s tc htr
  obtain ⟨c, hc, hdr⟩ := SFLean.Full.W.LNX018.DensitySelectionStatement_holds hScales s gc hgr
  have he : c.toThermalChoice = tc := by
    change c.toGroupChoice.toThermalChoice = tc
    rw [hc, hgc]
  have hec : c.toRouteChoice = rc := by
    change c.toThermalChoice.toRouteChoice = rc
    rw [he, htc]
  refine ⟨c, ⟨hdr, ?_, ?_⟩, ?_⟩
  · rw [he]
    exact htg
  · change routeSource c.toRouteChoice
    rw [hec]
    exact hsource
  · change FullAreaMomentSource c.toRouteChoice.constants
    rw [hec]
    exact hfull

end SFLean.Full.Contrib.CC01.Model.Route
