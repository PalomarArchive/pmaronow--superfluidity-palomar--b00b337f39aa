module

public import SFLean.Full.Torus.Parameters

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LTX049
open SFLean.Full.Torus

lemma h5_enlarge_final {Cell : Type} (model : SFLean.Skeleton.RouteModel Cell)
    (active : Finset Cell) (scale : ℕ) (rc : SFLean.Skeleton.RouteConstants)
    (h : SFLean.Skeleton.H5 model active scale rc) :
    SFLean.Skeleton.H5 model active scale
      { rc with Cfin := fun c => max 1 (rc.Cfin c) } := by
  rcases h with ⟨hm, hr, hp, hR, hRc, hk, hp0, ha, hc, hw, hout, hrej, hpair, hfin⟩
  refine ⟨hm, hr, hp, hR, hRc, hk, hp0, ha, hc, ?_, hout, hrej, hpair, ?_⟩
  · intro c hc
    exact ⟨(hw c hc).1, le_trans zero_le_one (le_max_left _ _)⟩
  · intro c p ε b hc hpos hbase hε hκ hprob hactive hrare
    exact (hfin c p ε b hc hpos hbase hε hκ hprob hactive hrare).trans
      (ENNReal.ofReal_le_ofReal (add_le_add_right
        (div_le_div_of_nonneg_right (le_max_right 1 (rc.Cfin c))
          (show (0 : ℝ) ≤ scale from Nat.cast_nonneg scale)) 1))

theorem RouteSelectionStatement_holds : SFLean.Full.Torus.RouteSelectionStatement := by
  intro hpackage
  obtain ⟨κ, ξ, C, Cacc, penv, hκ, hξ, hC, hacc, henv, hsource, _⟩ :=
    hpackage 123 125 (by omega) (by omega)
  let old := SFLean.Full.Routes.routeConstants 123 125 κ ξ C Cacc penv
  let rc : SFLean.Skeleton.RouteConstants :=
    { old with Cfin := fun c => max 1 (old.Cfin c) }
  let ε : ℝ := κ/4
  let crec : ℝ := Real.log 4 + rc.Cch*ε + 2
  let pmax : ℝ := min (1/4) (min rc.p0
    (min (1/(2*(Cacc+1))) (min (penv (2*crec)) (penv rc.crossExponent/2))))
  have hcch : 0 ≤ rc.Cch := by dsimp [rc, old, SFLean.Full.Routes.routeConstants]; positivity
  have hcross : 0 ≤ rc.crossExponent := by
    dsimp [SFLean.Skeleton.RouteConstants.crossExponent,
      SFLean.Skeleton.RouteConstants.theta]
    exact mul_nonneg (le_min (by dsimp [rc, old, SFLean.Full.Routes.routeConstants]; positivity)
      (by positivity)) hcch
  have hrec : 0 ≤ 2*crec := by
    have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hprod : 0 ≤ rc.Cch*ε := mul_nonneg hcch (by dsimp [ε]; positivity)
    dsimp [crec]
    linarith
  have hp : 0 < pmax := by
    dsimp [pmax]
    refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
    · norm_num [rc, old, SFLean.Full.Routes.routeConstants]
    · positivity
    · exact henv _ hrec
    · exact half_pos (henv _ hcross)
  have hb : pmax ≤ 1/4 ∧ pmax ≤ rc.p0 ∧ pmax ≤ 1/(2*(Cacc+1)) ∧
      pmax ≤ penv (2*crec) ∧ pmax ≤ penv rc.crossExponent/2 := by
    dsimp [pmax]
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  have haccprod : Cacc*pmax ≤ 1/2 := by
    have hd : 0 < 2*(Cacc+1) := by positivity
    have hmul := (le_div_iff₀ hd).mp hb.2.2.1
    nlinarith
  refine ⟨⟨rc, ε, crec, pmax, pmax/4⟩, ?_, ?_⟩
  · change 0 < ε ∧ 0 < pmax ∧ pmax < 1/2 ∧ 0 < pmax/4 ∧ pmax/4 < pmax/2 ∧
      0 < rc.κ ∧ ε ≤ rc.κ/4 ∧ 0 ≤ rc.Cch ∧ 0 ≤ rc.Cacc ∧
      Real.log 4+rc.Cch*ε+1 < crec ∧ pmax ≤ rc.p0 ∧ rc.Cacc*pmax ≤ 1/2 ∧
      pmax ≤ rc.penv (2*crec) ∧ 2*pmax ≤ rc.penv rc.crossExponent ∧
      (∀ c ≥ 0, 1 ≤ rc.Cfin c) ∧ 123 ≤ rc.R ∧ rc.R+2 ≤ rc.Rc
    refine ⟨by dsimp [ε]; positivity, hp, by linarith [hb.1], by positivity,
      by linarith, hκ, le_rfl, hcch, hacc, ?_, hb.2.1, haccprod,
      hb.2.2.2.1, by change 2*pmax ≤ penv rc.crossExponent; linarith [hb.2.2.2.2],
      ?_, by norm_num [rc, old, SFLean.Full.Routes.routeConstants],
      by norm_num [rc, old, SFLean.Full.Routes.routeConstants]⟩
    · dsimp [crec]; linarith
    · intro c _; exact le_max_left _ _
  · intro K hK
    exact h5_enlarge_final _ _ _ old (hsource K hK)

end SFLean.Full.W.LTX049
