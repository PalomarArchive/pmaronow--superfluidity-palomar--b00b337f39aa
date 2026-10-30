module

public import SFLean.W.AMM10.Restart
public import SFLean.W.AMM45.DeterministicMarkov
public import SFLean.W.AMM46.ExitStopAdapted
public import SFLean.W.AMM47.GridMarkov
public import SFLean.W.AMM48.ExitMarkov
public import SFLean.W.AMM.Stopping
public import SFLean.W.AMM.Free

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID16
open SFLean.Full.Defs.Paths (Time R3)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM10
open SFLean.Full.W.AMM10

theorem StrongMarkovExitStatement_holds : StrongMarkovExitStatement :=
  strongMarkovExit_assembly AMM.FreeLawProbabilityStatement_holds
    AMM45.DeterministicMarkovStatement_holds AMM46.ExitStopAdaptedStatement_holds
    AMM.ExitStopApproximationStatement_holds
    AMM47.GridMarkovFromDeterministicStatement_holds
    AMM48.ExitMarkovFromGridStatement_holds

/-- Restart the transform at any positive duration. -/
theorem exitLaplace_restart (s u : ℝ) (k : ℕ) (y : R3) (hu : 0 < u) :
    exitLaplaceIntegral s u (k+1) y ≤
      ∫⁻ z, exitWeight s u 1 z *
        exitLaplaceIntegral s (u*(1-(firstExitStop z).val)) k (z (firstExitStop z))
        ∂motion u y := by
  let H : (Time × SinglePath) × SinglePath → ℝ≥0∞ := fun p =>
    restartFactor s u p.1 * exitWeight s (u*(1-p.1.1.val)) k p.2
  have hH : Measurable H := ((restartFactor_measurable s u).comp measurable_fst).mul
    (exitWeight_parameter_measurable s u k)
  calc
    _ ≤ ∫⁻ z, exitWeight s u 1 z *
        exitWeight s (u*(1-(firstExitStop z).val)) k (futurePath z (firstExitStop z))
        ∂motion u y := lintegral_mono (exitWeight_restart_le s u k)
    _ = ∫⁻ z, H (stoppingPair z) ∂motion u y := by
      apply lintegral_congr
      intro z
      change _ = restartFactor s u (firstExitStop z, stoppedPath z (firstExitStop z))*_
      rw [restartFactor_stoppingData]
      rfl
    _ = ∫⁻ z, ∫⁻ w, H (stoppingData z, w)
        ∂motion (u*(1-(firstExitStop z).val)) (z (firstExitStop z)) ∂motion u y :=
      stopped_joint_markov StrongMarkovExitStatement_holds u hu y H hH
    _ = _ := by
      apply lintegral_congr
      intro z
      change (∫⁻ w, restartFactor s u (stoppingData z)*
          exitWeight s (u*(1-(firstExitStop z).val)) k w
          ∂motion (u*(1-(firstExitStop z).val)) (z (firstExitStop z))) = _
      rw [lintegral_const_mul _ (exitWeight_measurable s (u*(1-(firstExitStop z).val)) k)]
      change restartFactor s u (firstExitStop z, stoppedPath z (firstExitStop z))*_ = _
      rw [restartFactor_stoppingData]
      rfl

/-- A uniform one-exit transform bound iterates without a duration cap. -/
theorem exitLaplace_bound (s b : ℝ) (hb : 0 ≤ b)
    (hsingle : ∀ u y, 0 < u → exitLaplaceIntegral s u 1 y ≤ ENNReal.ofReal b)
    (u : ℝ) (k : ℕ) (y : R3) (hu : 0 < u) :
    exitLaplaceIntegral s u k y ≤ ENNReal.ofReal (b^k) := by
  induction k generalizing u y with
  | zero => simp [exitLaplaceIntegral_zero]
  | succ k ih =>
    calc
      _ ≤ ∫⁻ z, exitWeight s u 1 z *
          exitLaplaceIntegral s (u*(1-(firstExitStop z).val)) k (z (firstExitStop z))
          ∂motion u y := exitLaplace_restart s u k y hu
      _ ≤ ∫⁻ z, exitWeight s u 1 z * ENNReal.ofReal (b^k) ∂motion u y := by
        apply lintegral_mono
        intro z
        have hv : 0 < u*(1-(firstExitStop z).val) :=
          mul_pos hu (by linarith [firstExitStop_le_half z])
        dsimp only
        gcongr
        exact ih _ _ hv
      _ = exitLaplaceIntegral s u 1 y * ENNReal.ofReal (b^k) :=
        lintegral_mul_const _ (exitWeight_measurable s u 1)
      _ ≤ ENNReal.ofReal b * ENNReal.ofReal (b^k) := by
        gcongr
        exact hsingle u y hu
      _ = ENNReal.ofReal (b^(k+1)) := by
        rw [← ENNReal.ofReal_mul hb, pow_succ']

end SFLean.Full.W.RESID16
