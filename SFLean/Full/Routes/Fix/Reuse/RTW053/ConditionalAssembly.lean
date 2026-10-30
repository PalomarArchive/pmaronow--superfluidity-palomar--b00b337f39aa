module

-- Reused proof work from RTW053.
public import SFLean.Full.Routes.Fix.Reuse.RTW053.WindingTests

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW053

open SFLean.Full.Routes

theorem windingConditionalStep_of_nodes
    (hperiodic : GeneralDyadicPeriodicStatement)
    (hpoint : WindingPointwiseTestsStatement)
    (hsoftsum : SoftTestSummationStatement) : WindingConditionalStepStatement := by
  intro R Rc hRc
  obtain ⟨Cs,hCs,hsoft,_⟩ := hsoftsum Rc hRc
  let Mh : ℝ := 3*(2*(R : ℝ)+3)^3
  have hMh : 0 ≤ Mh := by dsimp [Mh]; positivity
  refine ⟨8*cdensity^2*(Mh+Cs), by positivity, ?_⟩
  intro K hK
  dsimp only
  intro u v huv hv
  have hp (ω : WindingSeed K) := (hpoint R Rc K hRc hK ω).1
  have hDh : (1 : ℝ) ≤ 6*(2*(R : ℝ)+3) := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hDs : (1 : ℝ) ≤ 12*((Rc : ℝ)+1) := by nlinarith [Nat.cast_nonneg (α := ℝ) Rc]
  have hh := winding_paired_bound_of_general hperiodic K R Rc u v hK huv hv
    (hardTest (R+1)) (3*(2*((R+1 : ℕ) : ℝ)+1)) Mh (6*(2*(R : ℝ)+3)) hMh hDh
    (fun ω x => (hp ω).1 x |>.1) (fun ω x => (hp ω).1 x |>.2)
    (fun ω t => (hpoint R Rc K hRc hK ω).2 t)
  have hs := winding_paired_bound_of_general hperiodic K R Rc u v hK huv hv
    (softTest Rc) (2*3*((Rc : ℝ)+1)) Cs (12*((Rc : ℝ)+1)) hCs hDs
    (fun ω x => (hp ω).2 x |>.1) (fun ω x => (hp ω).2 x |>.2) (hsoft K hK)
  filter_upwards [hh, hs] with z hz hz'
  change condExp ((windingTests K R Rc).past u) ((windingLaw K).prod (windingLaw K))
      ((windingTests K R Rc).hard v) z +
    condExp ((windingTests K R Rc).past u) ((windingLaw K).prod (windingLaw K))
      ((windingTests K R Rc).soft v) z ≤ _
  calc
    _ ≤ 2*(4*cdensity^2*((v-u : ℕ) : ℝ)^(-(3 : ℝ)/2))*Mh +
        2*(4*cdensity^2*((v-u : ℕ) : ℝ)^(-(3 : ℝ)/2))*Cs := add_le_add hz hz'
    _ = _ := by ring

end SFLean.Full.Routes.Fix.Reuse.RTW053
