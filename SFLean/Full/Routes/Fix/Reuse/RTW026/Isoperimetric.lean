module

-- Reused proof work from RTW026.
public import SFLean.Full.Routes.Fix.Reuse.RTW026.CoordinateVariation

@[expose] public section

namespace SFLean.Full.Routes.Fix.Reuse.RTW026

open SFLean.Full.Routes

theorem AreaIsoperimetricStatement_holds : SFLean.Full.Routes.AreaIsoperimetricStatement := by
  intro P hc
  have ha := AreaVariationStatement_holds P hc
  have hl : (variation P 0 : ℝ) + (variation P 1 : ℝ) ≤ (P.length : ℝ) := by
    exact_mod_cast variation_sum_le_length P hc
  have hn : (0 : ℝ) ≤ P.length := Nat.cast_nonneg _
  have hv : (0 : ℝ) ≤ (variation P 0 : ℝ) + (variation P 1 : ℝ) :=
    add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hs := mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hn hv)
  nlinarith [sq_nonneg ((variation P 0 : ℝ) - (variation P 1 : ℝ))]

end SFLean.Full.Routes.Fix.Reuse.RTW026
