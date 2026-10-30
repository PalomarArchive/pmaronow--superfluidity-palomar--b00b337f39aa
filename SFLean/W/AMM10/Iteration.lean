module

public import SFLean.W.AMM10.Laplace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.W.AMM10
open SFLean.Full.Defs.Paths (R3)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM10

theorem firstExitStop_le_half (z : SinglePath) : (firstExitStop z).val ≤ 1/2 := by
  have he := (F2SAN005.exitTime_mem_time z 1).1
  have hm : 0 ≤ min (exitTime z 1) (1/2) := le_min he (by norm_num)
  change min 1 (max 0 (min (exitTime z 1) (1/2))) ≤ 1/2
  rw [max_eq_right hm]
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem exitLaplaceIntegral_zero (s u : ℝ) (y : R3) :
    exitLaplaceIntegral s u 0 y = 1 := by
  have : IsProbabilityMeasure (motion u y) := AFC.motion_probability u y
  simp [exitLaplaceIntegral, exitWeight, exitTime]

theorem ExitLaplaceIterationStatement_of_restart
    (hrestart : ExitRestartIntegralStatement) : ExitLaplaceIterationStatement := by
  intro _ hmarkov s b hs hb hsingle u k y hu hu1
  induction k generalizing u y with
  | zero => simp [exitLaplaceIntegral_zero]
  | succ k ih =>
    calc
      _ ≤ ∫⁻ z, exitWeight s u 1 z *
          exitLaplaceIntegral s (u*(1-(firstExitStop z).val)) k (z (firstExitStop z))
          ∂motion u y := hrestart hmarkov s u k y hs hu hu1
      _ ≤ ∫⁻ z, exitWeight s u 1 z * ENNReal.ofReal (b^k) ∂motion u y := by
        apply lintegral_mono
        intro z
        have hv : 0 < u*(1-(firstExitStop z).val) :=
          mul_pos hu (by linarith [firstExitStop_le_half z])
        have hv1 : u*(1-(firstExitStop z).val) ≤ 1 :=
          (mul_le_of_le_one_right hu.le (by linarith [(firstExitStop z).property.1])).trans hu1
        dsimp only
        gcongr
        exact ih _ _ hv hv1
      _ = exitLaplaceIntegral s u 1 y * ENNReal.ofReal (b^k) :=
        lintegral_mul_const _ (exitWeight_measurable s u 1)
      _ ≤ ENNReal.ofReal b * ENNReal.ofReal (b^k) := by
        gcongr
        exact hsingle u y hu hu1
      _ = ENNReal.ofReal (b^(k+1)) := by
        rw [← ENNReal.ofReal_mul hb, pow_succ']

end SFLean.Full.W.AMM10
