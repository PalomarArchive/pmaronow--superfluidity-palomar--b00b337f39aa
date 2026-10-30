module

public import SFLean.Full.Contrib.ACAL.Close
public import SFLean.W.F2TA002.Comparison
public import SFLean.W.F2TA003.CloseMoment
public import SFLean.W.THW060.Barrier

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SFLean.Full.W.ACAL
open SFLean.Full.Contrib.ACAL
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem CloseComparisonStatement_holds : SFLean.Full.Contrib.ACAL.CloseComparisonStatement :=
  SFLean.Full.W.F2TA002.CloseComparisonStatementV2_holds

theorem CloseMomentStatement_holds : SFLean.Full.Contrib.ACAL.CloseMomentStatement :=
  SFLean.Full.W.F2TA003.CloseMomentStatementV2_holds

theorem cube_le_self (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) : b^3 ≤ b := by
  have h2 : b*b ≤ b := mul_le_of_le_one_right hb hb1
  nlinarith [mul_le_mul_of_nonneg_right h2 hb]

theorem absorption_radius (a Cgrad : ℝ) (ha : 0 < a) (hgrad : 0 < Cgrad) :
    ∃ bmax : ℝ, 0 < bmax ∧ bmax < 1 ∧ ∀ alpha b : ℝ,
      1 ≤ alpha → 0 < b → b ≤ bmax → 2*(Cgrad+1) ≤ a*alpha*b⁻¹^3 := by
  let bmax := min (1/2 : ℝ) (a/(2*(Cgrad+1)))
  have hc : 0 < 2*(Cgrad+1) := by positivity
  refine ⟨bmax, lt_min (by norm_num) (div_pos ha hc), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · intro alpha b halpha hb hmax
    have hb1 : b ≤ 1 := (hmax.trans (min_le_left _ _)).trans (by norm_num)
    have hba : b ≤ a/(2*(Cgrad+1)) := hmax.trans (min_le_right _ _)
    have hlin := (le_div_iff₀ hc).mp hba
    have hcube := mul_le_mul_of_nonneg_left (cube_le_self b hb.le hb1) hc.le
    have halpha' := mul_le_mul_of_nonneg_left halpha ha.le
    have hpay : 2*(Cgrad+1)*b^3 ≤ a*alpha := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpay (show 0 ≤ b⁻¹^3 by positivity)
    have hid : b^3*b⁻¹^3 = 1 := by field_simp
    simpa only [mul_assoc, hid, mul_one] using hmul

theorem low_rate (apenalty B Cphi : ℝ) (ha : 0 < apenalty) (hB : 0 < B) (hC : 0 < Cphi) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ alpha T : ℝ, 1 ≤ alpha → T ≤ 1 →
      a*(B*alpha+Cphi+T) ≤ apenalty*alpha := by
  let a := min 1 (apenalty/(B+Cphi+1))
  have hden : 0 < B+Cphi+1 := by positivity
  refine ⟨a, lt_min zero_lt_one (div_pos ha hden), min_le_left _ _, ?_⟩
  intro alpha T halpha hT
  have hapos : 0 < a := lt_min zero_lt_one (div_pos ha hden)
  have hbudget := (le_div_iff₀ hden).mp (min_le_right 1 (apenalty/(B+Cphi+1)))
  have hbound : B*alpha+Cphi+T ≤ (B+Cphi+1)*alpha := by
    nlinarith [mul_le_mul_of_nonneg_left halpha (by positivity : 0 ≤ Cphi+1)]
  calc
    _ ≤ a*((B+Cphi+1)*alpha) := mul_le_mul_of_nonneg_left hbound hapos.le
    _ = (a*(B+Cphi+1))*alpha := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (by linarith)

end SFLean.Full.W.ACAL
