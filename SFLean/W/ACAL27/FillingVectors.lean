module

public import SFLean.W.ACAL27.Iteration

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL27

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem FillingVectorsStatement_holds :
    SFLean.Full.Contrib.ACAL.FillingVectorsStatement := by
  rintro ⟨Co, hCo, horb⟩ ⟨Ci, hCi, _, _, hins⟩ hrms
  let C := max 1 (Ci*Co)
  have hC : 1 ≤ C := le_max_left _ _
  have hCC : Ci*Co ≤ C := le_max_right _ _
  have hCi0 : 0 ≤ Ci := le_trans (by norm_num) hCi
  refine ⟨C, hC, ?_⟩
  intro p eta hp heta _ hsmall A hA hAI
  have hD : 0 < density p := hp.2.2.2.2
  have ha : 0 < p.alpha := hp.2.2.1
  have hr : 0 < radius p := div_pos ha hD
  have hcard : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  obtain ⟨w, hw, hwS, hwb, hwe⟩ := horb p.geometry hp.1 A hA hAI
  have hwb0 : 0 ≤ w.bound := hw.2.2.2.2.1
  let k := fillingNumber p A eta
  have hk : (k : ℝ) ≤ eta*density p*(A.card : ℝ) := by
    apply Nat.floor_le
    positivity
  have hcut : Ci*w.bound*(k : ℝ)*(radius p)^3 ≤ 1/4 := by
    calc
      _ ≤ Ci*(Co/(A.card : ℝ))*(eta*density p*(A.card : ℝ))*(radius p)^3 := by
        gcongr
      _ = (Ci*Co)*eta*p.alpha^3/(density p)^2 := by
        dsimp only [radius]
        field_simp [ne_of_gt hD, ne_of_gt hcard]
      _ ≤ C*eta*p.alpha^3/(density p)^2 := by gcongr
      _ ≤ 1/4 := hsmall
  obtain ⟨v, hv, hvn, hve, hvS⟩ :=
    symmetric_filling Ci hins hrms p.geometry hp.1 (radius p) hr w hw k hcut
      (centralRegion p.geometry A (1/8)) hwS
  refine ⟨v, hv, hvn, hve.trans ?_, hvS⟩
  calc
    Ci*(k : ℝ)*(w.cost+w.bound*(k : ℝ)*radius p) ≤
        Ci*(k : ℝ)*(Co+(Co/(A.card : ℝ))*(k : ℝ)*radius p) := by
      gcongr
    _ = (Ci*Co)*(k : ℝ)*(1+radius p*(k : ℝ)/(A.card : ℝ)) := by ring
    _ ≤ C*(k : ℝ)*(1+radius p*(k : ℝ)/(A.card : ℝ)) := by gcongr

end SFLean.Full.W.ACAL27
