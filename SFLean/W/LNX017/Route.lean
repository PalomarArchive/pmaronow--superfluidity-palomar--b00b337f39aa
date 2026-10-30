module

public import SFLean.Full.NCRI.Choices

@[expose] public section

noncomputable section
open MeasureTheory
namespace SFLean.Full.W.LNX017
open SFLean.Full.NCRI

theorem h5_enlarge_final {Cell : Type} (r : SFLean.Skeleton.RouteModel Cell)
    (active : Finset Cell) (scale : ℕ) (rc : SFLean.Skeleton.RouteConstants)
    (h : SFLean.Skeleton.H5 r active scale rc) :
    SFLean.Skeleton.H5 r active scale {rc with Cfin := fun b => max 1 (rc.Cfin b)} := by
  rcases h with ⟨hmeas, hrouter, hprob, hR, hRc, hκ, hp0, hAcc, hCh,
    henv, hvalid, haccept, hstable, hmoment⟩
  refine ⟨hmeas, hrouter, hprob, hR, hRc, hκ, hp0, hAcc, hCh,
    ?_, hvalid, haccept, hstable, ?_⟩
  · intro b hb
    exact ⟨(henv b hb).1, (henv b hb).2.trans (le_max_right _ _)⟩
  · intro b p ε μ hb hp hpenv hε hεκ hμ hactive hrare
    apply (hmoment b p ε μ hb hp hpenv hε hεκ hμ hactive hrare).trans
    apply ENNReal.ofReal_le_ofReal
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (le_max_right (1 : ℝ) (rc.Cfin b))
        (show (0 : ℝ) ≤ (scale : ℝ) from Nat.cast_nonneg scale))

theorem RouteSelectionStatement_holds : SFLean.Full.NCRI.RouteSelectionStatement := by
  intro hRoute
  obtain ⟨κ, ξ, C, Cacc, penv, hκ, hξ, hC, hCacc, hpenv, hSource⟩ :=
    hRoute 123 125 (by norm_num) (by norm_num)
  let base := SFLean.Full.Routes.routeConstants 123 125 κ ξ C Cacc penv
  let constants : SFLean.Skeleton.RouteConstants :=
    {base with Cfin := fun b => max 1 (base.Cfin b)}
  have hCh : 0 ≤ constants.Cch := by norm_num [constants, base,
    SFLean.Full.Routes.routeConstants]
  have hκ' : 0 < constants.κ := hκ
  have hAcc : 0 ≤ constants.Cacc := hCacc
  have hp0 : 0 < constants.p0 := by norm_num [constants, base,
    SFLean.Full.Routes.routeConstants]
  let ε := κ / 4
  have hε : 0 < ε := div_pos hκ (by norm_num)
  let crec := Real.log 4 + constants.Cch * ε + 2
  have hrec : Real.log 4 + constants.Cch * ε + 1 < crec := by dsimp [crec]; linarith
  have hrecpos : 0 < crec := by
    have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hprod : 0 ≤ constants.Cch * ε := mul_nonneg hCh hε.le
    dsimp [crec]
    linarith
  have hcross : 0 ≤ constants.crossExponent := by
    unfold SFLean.Skeleton.RouteConstants.crossExponent SFLean.Skeleton.RouteConstants.theta
    apply mul_nonneg _ hCh
    exact le_min (by positivity) (by positivity)
  have henvrec : 0 < constants.penv (2 * crec) := hpenv _ (by positivity)
  have henvcross : 0 < constants.penv constants.crossExponent := hpenv _ hcross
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
  refine ⟨c, ?_, ?_⟩
  · refine ⟨hε, hp, ?_, ?_, ?_, hκ', le_rfl, hCh, hAcc,
      hrec, hp0', hAccp, hprec, hpcross, ?_, ?_, ?_⟩
    · change p < 1/2
      linarith
    · change 0 < p/4
      positivity
    · change p/4 < p/2
      linarith
    · intro b _
      exact le_max_left _ _
    · norm_num [c, constants, base, SFLean.Full.Routes.routeConstants]
    · norm_num [c, constants, base, SFLean.Full.Routes.routeConstants]
  · intro H hH x
    exact h5_enlarge_final _ _ _ base (hSource H hH x)

end SFLean.Full.W.LNX017
