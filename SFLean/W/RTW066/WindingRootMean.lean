module

public import SFLean.W.RTW066.Tests

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW066
open SFLean.Full.Routes

theorem WindingRootMeanStatement_holds : SFLean.Full.Routes.WindingRootMeanStatement := by
  intro R Rc hRc
  let Dh : ℝ := (2*((R+1:ℕ):ℝ)+1)^3
  let dh : ℝ := 6*(2*(R:ℝ)+3)
  let ds : ℝ := 12*((Rc:ℝ)+1)
  let Ch : ℝ := 12*Dh/dh
  let Cs : ℝ := 12*softSeries Rc/ds
  have hDh : 0 ≤ Dh := by dsimp [Dh]; positivity
  have hdh : 0 < dh := by dsimp [dh]; positivity
  have hds : 0 < ds := by dsimp [ds]; positivity
  have hCh : 0 ≤ Ch := div_nonneg (mul_nonneg (by norm_num) hDh) hdh.le
  have hCs : 0 ≤ Cs := div_nonneg (mul_nonneg (by norm_num) (softSeries_nonneg Rc)) hds.le
  refine ⟨Ch+Cs, add_nonneg hCh hCs, ?_⟩
  intro K hK
  letI : NeZero K := ⟨by omega⟩
  have hKr : 0 ≤ (K:ℝ) := by positivity
  have hh := windingSum_mean (hardTest (K := K) (R+1)) (hardTest_bounds (R+1))
    Dh dh hDh hdh (hardTest_grid_sum_le (R+1))
  have hs := windingSum_mean (softTest (K := K) Rc) (softTest_bounds Rc)
    (softSeries Rc) ds (softSeries_nonneg Rc) hds (softTest_grid_sum_le Rc hRc)
  have eh : (fun z : WindingSeed K × WindingSeed K =>
      ∑ u ∈ Finset.range ((windingTests K R Rc).horizon+1), (windingTests K R Rc).hard u z) =
      (fun z => windingSum (hardTest (R+1)) z / dh) := by
    funext z
    dsimp [windingTests, windingSum, dh]
    rw [Finset.sum_div]
  have es : (fun z : WindingSeed K × WindingSeed K =>
      ∑ u ∈ Finset.range ((windingTests K R Rc).horizon+1), (windingTests K R Rc).soft u z) =
      (fun z => windingSum (softTest Rc) z / ds) := by
    funext z
    dsimp [windingTests, windingSum, ds]
    rw [Finset.sum_div]
  unfold testFirst
  rw [eh, es]
  refine ⟨hh.1, hs.1, hh.2.trans ?_, hs.2.trans ?_⟩
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hCs) hKr
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hCh) hKr

end SFLean.Full.W.RTW066
