module

public import SFLean.W.AMM10.JointMarkov
public import SFLean.W.AMM10.RestartGeometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.W.AMM10
open SFLean.Full.Defs.Paths (Time)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM10

theorem exitWeight_parameter_measurable (s u : ℝ) (k : ℕ) :
    Measurable (fun p : (Time × SinglePath) × SinglePath =>
      exitWeight s (u*(1-p.1.1.val)) k p.2) := by
  have ht : Measurable (fun p : (Time × SinglePath) × SinglePath => exitTime p.2 k) :=
    (F2SAN005.measurable_exitTime k).comp measurable_snd
  have ha : Measurable (fun p : (Time × SinglePath) × SinglePath => p.1.1.val) :=
    measurable_fst.fst.subtype_val
  have hset := measurableSet_le ht (measurable_const : Measurable
    (fun _ : (Time × SinglePath) × SinglePath => (1/2 : ℝ)))
  have hExp : Measurable (fun p : (Time × SinglePath) × SinglePath =>
      ENNReal.ofReal (Real.exp (-s*(u*(1-p.1.1.val))*exitTime p.2 k))) := by
    fun_prop
  simpa only [exitWeight, Set.indicator, Set.mem_ofPred_eq] using
    Measurable.ite hset hExp (measurable_const : Measurable
      (fun _ : (Time × SinglePath) × SinglePath => (0 : ℝ≥0∞)))

theorem ExitRestartIntegralStatement_holds : ExitRestartIntegralStatement := by
  intro hmarkov s u k y _ hu _
  let H : (Time × SinglePath) × SinglePath → ℝ≥0∞ := fun p =>
    restartFactor s u p.1*exitWeight s (u*(1-p.1.1.val)) k p.2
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
      stopped_joint_markov hmarkov u hu y H hH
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

end SFLean.Full.W.AMM10
