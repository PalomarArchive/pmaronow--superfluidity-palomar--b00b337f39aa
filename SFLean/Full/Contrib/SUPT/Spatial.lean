module

public import SFLean.Full.Contrib.SUPT.Model

@[expose] public section

noncomputable section
open Set
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness

theorem compatible_exists (z : SpatialBudget) (hz : BudgetValid z) :
    ∃ s, BaseSpatial s ∧ Compatible z s := by
  let e := min (1/2 : ℝ) (z.ellMax/2)
  let θ := e/16
  let b := min (z.bMax/2) (min (1/2 : ℝ) (θ/(2*(z.closeCost+1))))
  have he : 0 < e := lt_min (by norm_num) (div_pos hz.2.1 (by norm_num))
  have he1 : e ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hez : e ≤ z.ellMax := (min_le_right _ _).trans (by linarith [hz.2.1])
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hc : 0 < 2*(z.closeCost+1) := by linarith [hz.2.2.2]
  have hb : 0 < b := lt_min (div_pos hz.2.2.1 (by norm_num))
    (lt_min (by norm_num) (div_pos hθ hc))
  have hbhalf : b ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hbz : b ≤ z.bMax := (min_le_left _ _).trans (by linarith [hz.2.2.1])
  have hbc : b ≤ θ/(2*(z.closeCost+1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hbc' := (le_div_iff₀ hc).mp hbc
  have hb3 : b^3 ≤ b := by
    have hb1 : b ≤ 1 := by linarith
    have hb2 : b*b ≤ b := mul_le_of_le_one_right hb.le hb1
    nlinarith [mul_le_mul_of_nonneg_right hb2 hb.le]
  have hpay : z.closeCost*b^3 ≤ θ := by
    have hh := mul_le_mul_of_nonneg_left hb3 hz.2.2.2.le
    nlinarith
  let C := max (max Thermal.regularityThreshold
    (256*(1+SFLean.Full.Thermal.Slab.cubicMean))) 1
  let s : SpatialData := ⟨max 2 z.alphaMin, e, θ, b, C⟩
  refine ⟨s, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨le_max_left _ _, he, he1, hθ, ?_, hb, by linarith, ?_⟩
    · change 3*θ < e/2
      dsimp [θ]
      linarith
    · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_right _ _)
  · exact ⟨le_max_right _ _, hez, hbz, hpay⟩

/-- The numerical spatial tuple exists without any analytic input. -/
theorem goodSpatial_exists : ∃ s, GoodSpatial s :=
  compatible_exists selectedBudget selectedBudget_valid

theorem goodSpatial_numerical {s : SpatialData} (hs : GoodSpatial s) :
    NumericalLocalConditions s := hs.1.1

theorem goodSpatial_rates {s : SpatialData} (hs : GoodSpatial s)
    (hcal : ∃ z, RateBudget z) : SpatialRates s :=
  (selectedBudget_rates hcal).2 s hs.1 hs.2

end SFLean.Full.Contrib.SUPT
