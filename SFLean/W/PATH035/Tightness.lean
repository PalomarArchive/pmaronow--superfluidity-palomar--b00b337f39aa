module

public import SFLean.Full.Winding.ScalingNodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.W.PATH035
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem TightnessFromMomentsStatement_holds : TightnessFromMomentsStatement := by
  intro ν _ C hC hm
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨∅, isCompact_empty, by simp [htop]⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let R : ℝ := Real.sqrt ((C + 1) / ε.toReal)
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos (by linarith) he)
  have hR2 : R ^ 2 = (C + 1) / ε.toReal := Real.sq_sqrt (by positivity)
  refine ⟨Metric.closedBall (0 : R3) R, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hb := meas_ge_le_lintegral_div
    (μ := ν k) (f := fun x : R3 => ENNReal.ofReal (‖x‖ ^ (2 : ℕ)))
    (by fun_prop) (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hR)) ENNReal.ofReal_ne_top
  calc
    (ν k) (Metric.closedBall (0 : R3) R)ᶜ ≤
        (ν k) {x : R3 | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ (2 : ℕ))} := by
      apply measure_mono
      intro x hx
      have hxR : R < ‖x‖ := by simpa using hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR.le hxR.le 2)
    _ ≤ (∫⁻ x : R3, ENNReal.ofReal (‖x‖ ^ (2 : ℕ)) ∂ν k) /
        ENNReal.ofReal (R ^ 2) := hb
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal (R ^ 2) := by
      gcongr
      simpa [radialMoment, Real.rpow_natCast] using hm k
    _ = ENNReal.ofReal (C / R ^ 2) := (ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR)).symm
    _ ≤ ENNReal.ofReal ε.toReal := by
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
      rw [hR2, mul_div_cancel₀ _ he.ne']
      linarith
    _ = ε := ENNReal.ofReal_toReal htop

end SFLean.Full.W.PATH035
