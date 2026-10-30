module

public import SFLean.Full.Area.SeriesNodes

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.ARW055
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem cross3_smul_left (c : ℝ) (v w : R3) : cross3 (c • v) w = c • cross3 v w := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct, PiLp.smul_apply]

theorem seriesPath_zero (hseries : GaussianSeriesStatement) (ξ : Noise3) :
    seriesPath ξ zeroTime = 0 := by
  ext i
  exact (hseries.2.2 (ξ i)).1

theorem singleLeftSum_initial (x : Path) (hx : x zeroTime = 0) :
    singleLeftSum 0 0 x = 0 := by
  have hz : meshTime 0 0 = zeroTime := by
    apply Subtype.ext
    simp [meshTime, zeroTime]
  simp only [singleLeftSum, pow_zero, Finset.sum_range_one, hz, hx, sub_zero]
  ext i
  fin_cases i <;> simp [cross3, crossProduct]

theorem SeriesIncrementStatement_holds : SeriesIncrementStatement := by
  intro hmid hseries hidentity
  filter_upwards [hmid hseries] with ξ hξ
  refine ⟨singleLeftSum_initial _ (seriesPath_zero hseries ξ), ?_⟩
  intro m
  unfold areaIncrement
  rw [hidentity]
  simp_rw [hξ m, cross3_smul_left]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  ring

end SFLean.Full.W.ARW055
