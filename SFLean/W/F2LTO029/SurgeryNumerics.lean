module

public import SFLean.Full.Fix2.LTOR.SurgeryBridge
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace SFLean.Full.W.F2LTO029

open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

/-- The useful fraction controls the reciprocal scale and the retained row budget. -/
theorem group_threshold_bounds (c : GroupChoice) (hc : GroupBounds c) :
    1 ≤ lambda0 c.toThermalChoice ∧
      (c.M : ℝ) ≤ lambda0 c.toThermalChoice * threshold c := by
  rcases hc with ⟨ht, hsize, _, _⟩
  rcases ht with ⟨_, _, _, _, _, _, _, hq, hq1⟩
  constructor
  · exact (le_div_iff₀ hq).2 (by linarith only [hq1])
  · have hhalf := (Nat.div_two_lt_floor
        (show 1 ≤ usefulFraction c.toThermalChoice * c.M / 4 by
          linarith only [hsize])).le
    change (c.M : ℝ) ≤ 8 / usefulFraction c.toThermalChoice *
      (⌊usefulFraction c.toThermalChoice * c.M / 4⌋₊ : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    linarith only [hhalf]

/-- All scalar tests in the generic surgery theorem hold for the prepared choices. -/
theorem SurgeryNumericsBridgeStatementV2_holds :
    SFLean.Full.Fix2.LTOR.SurgeryNumericsBridgeStatementV2 := by
  intro c hc p hp A ha
  obtain ⟨hgroup, hD0, hDmin, hK2000, hKrc, hsharp, hT, hgroups, hcells,
    hscales, hlocal⟩ := hc.1
  have hthreshold := group_threshold_bounds c.toGroupChoice hgroup
  obtain ⟨hthermal, hsize, htail, hgroupErr⟩ := hgroup
  obtain ⟨hr, hscBasic, hH, hℓH, ht1, hD02, hCt, hq, hq1⟩ := hthermal
  obtain ⟨heps, hpmax, hpmaxHalf, hp1, hp1half, hκ, hepsκ, hch, hacc,
    hrec, hbase0, haccbase, hbaseenv, hcrossenv, hfin, hR, hRc⟩ := hr
  rcases hp with ⟨hstand, ⟨hsc, ht, hpM, hpm⟩, hD, hK, _⟩
  rcases ha with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hM, hmst,
    _, _, _, _, _, _, _, _, hCint, _, _, hzlo, hzhi, heta1, _⟩
  have hbase : groupBase c.toGroupChoice < c.pmax := by
    unfold groupBase
    linarith only [hp1half, htail]
  have hcross : crossBase c.toGroupChoice < 2 * c.pmax := by
    unfold crossBase
    linarith only [hpmax, hp1half, htail]
  have hbase0' : 0 ≤ groupBase c.toGroupChoice := by
    unfold groupBase
    positivity
  have hcross0 : 0 ≤ crossBase c.toGroupChoice := by
    unfold crossBase
    positivity
  have hG : (model A).cmp.G = SFLean.Skeleton.massRatio c.t.val := by
    unfold SFLean.Surgery.ComparisonData.G SFLean.Skeleton.massRatio
    rw [hzhi, hzlo]
    norm_num [zplus, zminus, SFLean.Skeleton.zplus, SFLean.Skeleton.zminus,
      SFLean.Skeleton.gstar, ht, neg_div]
  have hη : ((model A).cmp.ηloc : ℝ) =
      4 * (247 ^ 3 : ℝ) * c.Ct * D p ^ (-1 / 4 : ℝ) := by
    simp only [SFLean.Surgery.ComparisonData.ηloc, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_ofNat]
    rw [hCint, heta1]
    norm_num
    ring
  have hlocal' := hlocal (D p) hD
  have hlocalHalf : 8 * ((model A).cmp.ηloc : ℝ) ≤ c.εmax / 2 := by
    rw [hη]
    exact hlocal'.trans (min_le_left _ _)
  refine ⟨hch, ?_⟩
  refine ⟨by omega, hKrc.trans hK,
    ⟨hbase0', by linarith only [hbase, hpmaxHalf]⟩,
    ⟨hcross0, by linarith only [hcross, hpmaxHalf]⟩,
    hthreshold.1, ?_, heps, hepsκ,
    (show Real.log 4 + c.rc.Cch * c.εmax ≤ c.crec by linarith only [hrec]),
    ?_, ?_, ?_, ?_⟩
  · rw [hM, hpM, hmst]
    exact hthreshold.2
  · exact le_min (hbase.le.trans hbase0) (hbase.le.trans hbaseenv)
  · exact hcross.le.trans hcrossenv
  · unfold SFLean.Surgery.epsilon
    rw [hmst, hG]
    change SFLean.Skeleton.C1 (SFLean.Skeleton.massRatio c.t.val)
      (lambda0 c.toThermalChoice) / (threshold c.toGroupChoice : ℝ) +
        8 * ((model A).cmp.ηloc : ℝ) ≤ c.εmax
    linarith only [hgroupErr, hlocalHalf]
  · change 8 * ((model A).cmp.ηloc : ℝ) ≤ c.rc.theta
    rw [hη]
    exact hlocal'.trans (min_le_right _ _)

end SFLean.Full.W.F2LTO029
