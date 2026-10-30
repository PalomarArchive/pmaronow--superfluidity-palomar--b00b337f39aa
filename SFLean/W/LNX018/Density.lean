module

public import SFLean.Full.NCRI.Choices
public import SFLean.Proofs.Skeleton.GroupsArithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace SFLean.Full.W.LNX018

open SFLean.Full.NCRI

lemma route_theta_pos (c : RouteChoice) (hc : routeRanges c) :
    0 < c.constants.theta := by
  rcases hc with ⟨he, hp, hpmax, hp1, hp1max, hk, hrest⟩
  exact lt_min (half_pos hk)
    (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)))

lemma comparison_pos (s : Spatial) (g : GroupChoice) (hg : groupRanges s g) :
    0 < comparisonConstant g := by
  rcases hg.1 with ⟨hr, hs, hH, hHell, ht1, hD0, hCt, hq, hq1⟩
  have htheta := route_theta_pos g.toRouteChoice hr
  rcases hr with ⟨he, hp, hpmax, hp1, hp1max, hk, heκ, hch, hacc,
    hrec, hp0, haccp, henv, henvx, hfin, hR, hRc⟩
  have hrecpos : 0 < g.reconstruction := by
    have hlog : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    have hprod := mul_nonneg hch he.le
    linarith
  have hfinstar : 0 < g.constants.Cfin (2*g.reconstruction) :=
    lt_of_lt_of_le zero_lt_one (hfin _ (by positivity))
  have hfinx : 0 < g.constants.Cfin g.constants.crossExponent :=
    lt_of_lt_of_le zero_lt_one (hfin _ (mul_nonneg htheta.le hch))
  have hden : 0 < 1 - Real.exp (-2 * min g.epsilon g.reconstruction) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hmin := lt_min he hrecpos
    linarith
  have hstar : 0 < SFLean.SkeletonB.Cstar (surgeryConstants g.toRouteChoice)
      g.epsilon g.reconstruction := by
    change 0 < (2 / (1 - Real.exp (-2 * min g.epsilon g.reconstruction))) *
      g.constants.Cfin (2*g.reconstruction)
    exact mul_pos (div_pos (by norm_num) hden) hfinstar
  have hcross : 0 < SFLean.SkeletonB.Ccross (surgeryConstants g.toRouteChoice) :=
    div_pos (mul_pos (by norm_num) hfinx) htheta
  unfold comparisonConstant
  exact mul_pos (by positivity)
    (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hstar.le) hcross)

theorem DensitySelectionStatement_holds : SFLean.Full.NCRI.DensitySelectionStatement := by
  intro hscale s g hg
  rcases hg.1 with ⟨hr, hs, hH, hHell, ht1, hD0, hCt, hq, hq1⟩
  have hM : (0 : ℝ) < g.M := by
    have hqM := hg.2.1
    by_contra hn
    have hprod := mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt hn)
    linarith
  have hell : 0 < s.ell := hs.1.2.1
  have htheta := route_theta_pos g.toRouteChoice hr
  have hmargin : 0 < min (g.epsilon/2) g.constants.theta :=
    lt_min (half_pos hr.1) htheta
  obtain ⟨Ds, hDs, hscales⟩ := hscale s hs g.t.val ⟨g.t.property, ht1⟩ 60 (by norm_num)
  have eLocal : ∀ᶠ D : ℝ in atTop,
      8*(4*(247^3 : ℝ)*g.Ct*D ^ (-(1/4) : ℝ)) ≤
        min (g.epsilon/2) g.constants.theta := by
    have hzero : Tendsto (fun D : ℝ => 8*(4*(247^3 : ℝ)*g.Ct*D ^ (-(1/4) : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).const_mul
          (4*(247^3 : ℝ)*g.Ct)).const_mul 8
    exact hzero.eventually_le_const hmargin
  have eCells : ∀ᶠ D : ℝ in atTop,
      1/(s.ell*(247^3 : ℝ)*g.Ct) ≤ D ^ (3/4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/4)).eventually_ge_atTop _
  have eTemperature : ∀ᶠ D : ℝ in atTop, s.alpha0/(16*Real.log D) ≤ 1/4 := by
    have hzero : Tendsto (fun D : ℝ => s.alpha0/(16*Real.log D)) atTop (𝓝 0) := by
      convert ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul
        (s.alpha0/16)) using 1 <;> simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    exact hzero.eventually_le_const (by norm_num)
  have eAll : ∀ᶠ D : ℝ in atTop,
      g.D0 ≤ D ∧ 2 < D ∧ Ds ≤ D ∧ (2*(247^3 : ℝ)*g.M*g.Ct)^4 ≤ D ∧
      1/(s.ell*(247^3 : ℝ)*g.Ct) ≤ D ^ (3/4 : ℝ) ∧
      8*(4*(247^3 : ℝ)*g.Ct*D ^ (-(1/4) : ℝ)) ≤
        min (g.epsilon/2) g.constants.theta ∧ s.alpha0/(16*Real.log D) ≤ 1/4 :=
    (eventually_ge_atTop g.D0).and ((eventually_gt_atTop 2).and
      ((eventually_ge_atTop Ds).and ((eventually_ge_atTop _).and
        (eCells.and (eLocal.and eTemperature)))))
  obtain ⟨Dmin, hAll⟩ := eventually_atTop.1 eAll
  rcases hAll Dmin le_rfl with ⟨hmin0, hmin2, hmins, hming, hminc, hminl, hmint⟩
  let c : Choices := ⟨g, Dmin, max (2^14) g.constants.K0⟩
  refine ⟨c, rfl, hg, hmin0, hmin2, hmint, comparison_pos s g hg,
    le_max_left _ _, le_max_right _ _, ?_⟩
  intro D hD
  rcases hAll D hD with ⟨hD0', hD2, hDs', hDg, hDc, hDl, hDt⟩
  obtain ⟨hlo, hup, hone, hglobal, hbudget⟩ :=
    SFLean.Skeleton.step7_groups (by norm_num : (0 : ℝ) < 247^3)
      hM hCt hell hDg hDc
  have hcount : 1 ≤ groupCount g D := by
    change 1 ≤ SFLean.Skeleton.mGroups (247^3 : ℝ) (g.M : ℝ) g.Ct D
    exact_mod_cast hone
  refine ⟨hcount, hbudget, hglobal, ?_, hDl.trans (min_le_right _ _), ?_⟩
  · change SFLean.Surgery.C1 (massRatio g.t.val) (lambda0 s g.toThermalChoice) /
        (badThreshold s g : ℝ) + 8*(4*(247^3 : ℝ)*g.Ct*D ^ (-(1/4) : ℝ)) ≤ g.epsilon
    have hhalf := hDl.trans (min_le_left _ _)
    linarith [hg.2.2.2]
  · exact hscales D hDs'

end SFLean.Full.W.LNX018
