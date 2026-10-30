module

public import SFLean.Full.Routes.Splits

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.RTW094

open SFLean.Full.Routes

/-- The fresh-block rectangle estimate yields the canonical weighted density bound. -/
theorem DyadicDensityDerivationStatement_holds :
    SFLean.Full.Routes.DyadicDensityDerivationStatement := by
  intro hblock hscale hrect u k hk A hA E hE
  obtain ⟨l, b, hu, huk, hk4, _⟩ := hblock u k hk
  have hvel : 0 ≤ cvel := by
    unfold cvel decay
    have hdecay := Real.rpow_le_one_of_one_le_of_nonpos
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : -(1 : ℝ) / 4 ≤ 0)
    linarith
  have hcoeff : 0 ≤ (2 * cvel * (2 : ℝ)^((3 : ℝ) * l / 4))⁻¹ := by
    positivity
  have hbound := ENNReal.ofReal_le_ofReal (hscale k l hk hk4)
  rw [ENNReal.ofReal_pow hcoeff] at hbound
  refine (hrect u k l b hk hu huk A hA E hE).trans ?_
  gcongr

end SFLean.Full.W.RTW094
