module

public import SFLean.W.LTX037.EventBounds

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal
open SFLean.Full.Defs.Paths SFLean.Full.Torus

namespace SFLean.Full.W.LTX037

theorem zminus_pos (p : SlabParams) : 0 < zminus p := by
  have ht := p.t.property
  unfold zminus
  positivity

theorem CollisionNormalizationStatement_holds : CollisionNormalizationStatement := by
  rintro ⟨C, hC, hcollision⟩ α0 t ht
  let z : ℝ := 0.98*(0.9 : ℝ)^2*
    ((4*Real.pi*t)^(-3/2 : ℝ)*Real.exp (-100/t))^2
  have hz : 0 < z := by
    dsimp [z]
    have htp : 0 < t := ht.1
    positivity
  let Ct := max (C*α0*t^(-3/2 : ℝ)/z) 1
  have hCt : 0 < Ct := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcoef : C*α0*t^(-3/2 : ℝ) ≤ Ct*z :=
    (div_le_iff₀ hz).mp (le_max_left _ _)
  refine ⟨Ct, hCt, ?_⟩
  intro p hp hα htime E hE hsep i hi j hj hmass k hk hki l hl hlj η hη
  have hDp : 0 < D p := lt_trans (by norm_num) hp.2.2.2.1
  have hpower : 0 ≤ D p^(-1/4 : ℝ) := Real.rpow_nonneg hDp.le _
  have hzdef : zminus p = z := by simp only [zminus, htime, z]
  have hmass' : ENNReal.ofReal z ≤ rowKernel p E i j univ := by
    simpa only [hzdef] using hmass
  calc
    rowKernel p E i j {ω | ¬ pass p E i k ω η} ≤
        singleBridge p E i j
          {ω | ω ∈ widened p E i j ∧ collidesOn p η ω univ} :=
      row_failure_le_collision p E i j k η
    _ ≤ ENNReal.ofReal (C*α0*t^(-3/2 : ℝ)*D p^(-1/4 : ℝ)) := by
      simpa only [hα, htime] using
        hcollision p hp E hE hsep i hi j hj k hk hki l hl hlj η hη
    _ ≤ ENNReal.ofReal ((Ct*D p^(-1/4 : ℝ))*z) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_right hcoef hpower]
    _ = ENNReal.ofReal (Ct*D p^(-1/4 : ℝ))*ENNReal.ofReal z :=
      ENNReal.ofReal_mul (mul_nonneg hCt.le hpower)
    _ ≤ ENNReal.ofReal (Ct*D p^(-1/4 : ℝ))*rowKernel p E i j univ :=
      mul_le_mul' le_rfl hmass'

end SFLean.Full.W.LTX037
