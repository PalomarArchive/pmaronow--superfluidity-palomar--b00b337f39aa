module

public import SFLean.Full.Fix2.LTOR.ScaledAssembly
public import SFLean.Proofs.Skeleton.GroupsArithmetic
public import SFLean.Proofs.Skeleton.ChiArithmetic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO023

open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem scaled_group_bounds (c : Choices) (hc : PreparedV2 c)
    (p : SlabParams) (hp : ScaledInput c p) :
    D p ^ (1 / 4 : ℝ) / (4 * (247 ^ 3 : ℝ) * p.M * c.Ct) ≤ (p.m : ℝ) ∧
    (p.m : ℝ) ≤ D p ^ (1 / 4 : ℝ) / (2 * (247 ^ 3 : ℝ) * p.M * c.Ct) ∧
    1 ≤ (p.m : ℝ) ∧
    (247 ^ 3 : ℝ) * p.m * p.M * c.Ct * D p ^ (-(1 / 4) : ℝ) ≤ 1 / 2 ∧
    (p.m : ℝ) * p.M ≤ p.sc.ℓ * D p / 2 := by
  rcases hc.1 with ⟨hg, hD0, hDmin, hK0, hKroute, hCsharp, htemp,
    hpow, hbudget, hscales, herr⟩
  rcases hg with ⟨hthermal, hM, htail, hthreshold⟩
  rcases hthermal with ⟨hr, hsc, hH, hHℓ, ht, hD0', hCt, hq, hq1⟩
  rcases hp.2.1 with ⟨hpsc, hpt, hpM, hpm⟩
  have hMr : (0 : ℝ) < c.M := by
    have hprod : 0 < usefulFraction c.toThermalChoice * c.M := by linarith
    exact pos_of_mul_pos_right hprod hq.le
  have hgroups := SFLean.Skeleton.step7_groups (by norm_num : (0 : ℝ) < 247 ^ 3)
    hMr hCt hsc.2.1 (hpow.trans hp.2.2.1)
    (hbudget.trans (Real.rpow_le_rpow (by linarith) hp.2.2.1 (by norm_num)))
  simpa [hpm, groups, hpM, hpsc] using hgroups

theorem VulnerableParameterBridgeStatementV2_holds :
    SFLean.Full.Fix2.LTOR.VulnerableParameterBridgeStatementV2 := by
  intro c hc p hp
  rcases hp.2.1 with ⟨hpsc, hpt, hpM, hpm⟩
  have hr : RouteBounds c.toRouteChoice := hc.1.1.1.1
  have hgroup := scaled_group_bounds c hc p hp
  refine ⟨?_, hgroup.2.2.2.2, ?_, hr.2.2.2.1, ?_⟩
  · exact hc.2.1.2.1 p hp.1 hpsc hpt (hc.1.2.1.trans hp.2.2.1)
  · simpa [qu, usefulFraction, SFLean.Skeleton.qu, hpsc, hpM] using hc.1.1.2.1
  · linarith [hr.2.2.1, hr.2.2.2.2.1]

theorem route_comparison_nonnegative (c : RouteChoice) (hc : RouteBounds c) :
    0 ≤ SFLean.SkeletonB.Cstar (surgeryRC c) c.εmax c.crec ∧
      0 ≤ SFLean.SkeletonB.Ccross (surgeryRC c) := by
  rcases hc with ⟨heps, hp, hp2, hp1, hp1max, hκ, hε, hCh, hAcc,
    hrec, hp0, hacc, hpenv, hpxenv, hfin, hR, hRc⟩
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcrec : 0 < c.crec := by nlinarith
  have he0 : 0 < SFLean.Surgery.epsilon0 c.εmax c.crec := lt_min heps hcrec
  have hden : 0 < 1 - Real.exp (-2 * SFLean.Surgery.epsilon0 c.εmax c.crec) := by
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hθ : 0 < SFLean.Surgery.thetaCross c.rc.κ c.rc.Cch := by
    unfold SFLean.Surgery.thetaCross
    exact lt_min (by positivity) (by positivity)
  have hcross : 0 ≤ SFLean.Surgery.cCross c.rc.κ c.rc.Cch := mul_nonneg hθ.le hCh
  constructor
  · change 0 ≤ SFLean.Surgery.sameGroupFactor c.εmax c.crec * c.rc.Cfin (2 * c.crec)
    exact mul_nonneg (div_nonneg (by norm_num) hden.le)
      (zero_le_one.trans (hfin _ (by linarith)))
  · change 0 ≤ 8 * c.rc.Cfin (SFLean.Surgery.cCross c.rc.κ c.rc.Cch) /
      SFLean.Surgery.thetaCross c.rc.κ c.rc.Cch
    exact div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (hfin _ hcross))) hθ.le

theorem ChiComparisonBridgeStatementV2_holds :
    SFLean.Full.Fix2.LTOR.ChiComparisonBridgeStatementV2 := by
  intro c hc p hp A hA hout
  have hnonneg := route_comparison_nonnegative c.toRouteChoice hc.1.1.1.1
  have hg := scaled_group_bounds c hc p hp
  rcases hA with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _, _,
    _, _, _, _, _, _, hCint, _, _, _, _, hη1, _⟩
  have hη : ((model A).cmp.ηloc : ℝ) =
      4 * (247 ^ 3 : ℝ) * (c.Ct * D p ^ (-(1 / 4) : ℝ)) := by
    norm_num [SFLean.Surgery.ComparisonData.ηloc, hCint, hη1]
  have hD : 0 < D p := by linarith [hp.1.2.2.2.1]
  have hCt : 0 < c.Ct := hc.1.1.1.2.2.2.2.2.2.1
  have hC : 0 < Csharp c.toGroupChoice := hc.1.2.2.2.2.2.1
  have hM : (0 : ℝ) < p.M := by exact_mod_cast hp.1.2.2.2.2.2.2.2.2.2
  have hchi := SFLean.Skeleton.chi_bound hnonneg.1 hnonneg.2
    (by norm_num : (0 : ℝ) < 247 ^ 3) hCt hM hD
    (Nat.cast_pos.mpr p.K.property) hg.2.2.1 hg.1
  have he : (-1 / 4 : ℝ) = -(1 / 4 : ℝ) := by norm_num
  have hreal : (SFLean.Variance.chiSq ((model A).μ.bind (model A).Q) (model A).μ).toReal ≤
      Csharp c.toGroupChoice * D p ^ (-1 / 4 : ℝ) / p.K.val := by
    apply hout.2.2.2.trans
    convert hchi using 1 <;>
      simp only [hm, hη, Csharp, hp.2.1.2.2.1, he, mul_assoc] <;> rfl
  exact (ENNReal.le_ofReal_iff_toReal_le hout.2.2.1.ne (by positivity)).2 hreal

end SFLean.Full.W.F2LTO023
