module

public import SFLean.W.RTX004.ConditionalTests
public import SFLean.W.RTW051.Pointwise
public import SFLean.W.RTW052.SoftTestSummation

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTX004

open SFLean.Full.Routes

theorem AreaConditionalStepStatement_holds : SFLean.Full.Routes.AreaConditionalStepStatement := by
  intro R Rc hRc
  obtain ⟨Cs, hCs, _, hsoft⟩ := SFLean.Full.W.RTW052.SoftTestSummationStatement_holds Rc hRc
  let Mh : ℝ := 10*(2*(R : ℝ)+7)^3
  have hMh : 0 ≤ Mh := by dsimp [Mh]; positivity
  refine ⟨8*(1024/cvel^2)*(Mh+Cs), by positivity, ?_⟩
  intro H hH x
  dsimp only
  intro u v huv hv
  have hp (ω : AreaSeed H) :=
    (SFLean.Full.W.RTW051.AreaPointwiseTestsStatement_holds R Rc H hRc hH x ω).1
  have hDh : (1 : ℝ) ≤ 80*(2*(R : ℝ)+7) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hDs : (1 : ℝ) ≤ 160*((Rc : ℝ)+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) Rc]
  have hh := area_test_conditional_bound H R Rc x u v huv hv
    (hardTest (R+3)) (10*(2*((R+3 : ℕ) : ℝ)+1)) Mh (80*(2*(R : ℝ)+7)) hMh hDh
    (fun ω y => ((hp ω).1 y).1) (fun ω y => ((hp ω).1 y).2)
    (fun ω t =>
      (SFLean.Full.W.RTW051.AreaPointwiseTestsStatement_holds R Rc H hRc hH x ω).2 t)
  have hs := area_test_conditional_bound H R Rc x u v huv hv
    (softTest Rc) (2*10*((Rc : ℝ)+1)) Cs (160*((Rc : ℝ)+1)) hCs hDs
    (fun ω y => ((hp ω).2 y).1) (fun ω y => ((hp ω).2 y).2) (hsoft H hH x)
  filter_upwards [hh, hs] with z hz hz'
  calc
    _ ≤ 8*(((1024/cvel^2)*((v-u : ℕ) : ℝ)^(-(3 : ℝ)/2))*Mh) +
        8*(((1024/cvel^2)*((v-u : ℕ) : ℝ)^(-(3 : ℝ)/2))*Cs) := add_le_add hz hz'
    _ = _ := by ring

end SFLean.Full.W.RTX004
