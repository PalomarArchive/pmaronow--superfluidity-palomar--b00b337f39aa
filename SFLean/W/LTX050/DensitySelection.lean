module

public import SFLean.Full.Torus.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace SFLean.Full.W.LTX050

open SFLean.Full.Torus

/-- The fixed route data give a positive cross-group error margin. -/
theorem route_theta_pos (c : RouteChoice) (hc : RouteBounds c) : 0 < c.rc.theta := by
  rcases hc with ⟨_, _, _, _, _, hk, _⟩
  exact lt_min (half_pos hk)
    (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 c.rc.Cch)))

/-- Both surgery coefficients have the signs needed for the comparison constant. -/
theorem group_Csharp_pos (g : GroupChoice) (hg : GroupBounds g) : 0 < Csharp g := by
  have htheta := route_theta_pos g.toRouteChoice hg.1.1
  rcases hg.1 with ⟨hr, _, _, _, _, _, hCt, _⟩
  rcases hr with ⟨heps, _, _, _, _, _, _, hCch, _, hrec, _, _, _, _, hfin, _⟩
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcrec : 0 < g.crec := by
    nlinarith [mul_nonneg hCch heps.le]
  have heps0 : 0 < SFLean.Surgery.epsilon0 g.εmax g.crec := lt_min heps hcrec
  have hden : 0 < 1 - Real.exp (-2 * SFLean.Surgery.epsilon0 g.εmax g.crec) := by
    have hexp : Real.exp (-2 * SFLean.Surgery.epsilon0 g.εmax g.crec) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hfinrec : 0 < g.rc.Cfin (2 * g.crec) :=
    lt_of_lt_of_le zero_lt_one (hfin _ (by positivity))
  have hfincross : 0 < g.rc.Cfin g.rc.crossExponent :=
    lt_of_lt_of_le zero_lt_one (hfin _ (mul_nonneg htheta.le hCch))
  have hCs : 0 ≤ SFLean.SkeletonB.Cstar (surgeryRC g.toRouteChoice) g.εmax g.crec := by
    change 0 ≤ (2 / (1 - Real.exp (-2 * SFLean.Surgery.epsilon0 g.εmax g.crec))) *
      g.rc.Cfin (2 * g.crec)
    positivity
  have hCx : 0 < SFLean.SkeletonB.Ccross (surgeryRC g.toRouteChoice) := by
    change 0 < 8 * g.rc.Cfin g.rc.crossExponent / g.rc.theta
    positivity
  dsimp only [Csharp]
  positivity

/-- Raise only the density and lattice thresholds, keeping the entire group choice. -/
theorem DensitySelectionStatement_holds : SFLean.Full.Torus.DensitySelectionStatement := by
  intro hscale g hg
  have hthermal := hg.1
  rcases hthermal with ⟨hr, hsc, _, _, ht, _, _, _⟩
  obtain ⟨Dscale, _, hDscale⟩ := hscale g.sc hsc g.t ht
  have hmargin : 0 < min (g.εmax / 2) g.rc.theta :=
    lt_min (half_pos hr.1) (route_theta_pos g.toRouteChoice hr)
  have eLocal : ∀ᶠ d : ℝ in atTop,
      8 * (4 * (247 ^ 3 : ℝ) * g.Ct * d ^ (-1 / 4 : ℝ)) ≤
        min (g.εmax / 2) g.rc.theta := by
    have hzero : Tendsto
        (fun d : ℝ => 8 * (4 * (247 ^ 3 : ℝ) * g.Ct * d ^ (-1 / 4 : ℝ)))
        atTop (nhds 0) := by
      simpa only [mul_assoc, neg_div, mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
          (8 * (4 * (247 ^ 3 : ℝ) * g.Ct))
    exact hzero.eventually_le_const hmargin
  have eCells : ∀ᶠ d : ℝ in atTop,
      1 / (g.sc.ℓ * (247 ^ 3 : ℝ) * g.Ct) ≤ d ^ (3 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop _
  have eTemperature : ∀ᶠ d : ℝ in atTop, g.sc.α0 / (16 * Real.log d) ≤ 1 / 4 := by
    have hzero : Tendsto (fun d : ℝ => g.sc.α0 / (16 * Real.log d))
        atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_inv_rev, Function.comp_apply, mul_zero, zero_mul,
        mul_comm, mul_left_comm, mul_assoc] using
          (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (g.sc.α0 / 16)
    exact hzero.eventually_le_const (by norm_num)
  obtain ⟨Dlocal, hlocal⟩ := eventually_atTop.1 eLocal
  obtain ⟨d, hd0, hdscale, hd2, hdgroups, hdcells, hdtemp, hdlocal⟩ :=
    ((eventually_ge_atTop g.D0).and ((eventually_ge_atTop Dscale).and
      ((eventually_gt_atTop 2).and
        ((eventually_ge_atTop ((2 * (247 ^ 3 : ℝ) * g.M * g.Ct) ^ 4)).and
          (eCells.and (eTemperature.and (eventually_ge_atTop Dlocal))))))).exists
  refine ⟨{ toGroupChoice := g, Dmin := d, K0 := max 2000 g.rc.K0 }, rfl, ?_⟩
  refine ⟨hg, hd0, hd2, le_max_left _ _, le_max_right _ _, group_Csharp_pos g hg,
    hdtemp, hdgroups, hdcells, ?_, ?_⟩
  · intro p hmatch _ hp hα
    exact hDscale p hmatch.1 hmatch.2.1 (hdscale.trans hp) hα
  · intro d' hd'
    exact hlocal d' (hdlocal.trans hd')

end SFLean.Full.W.LTX050
