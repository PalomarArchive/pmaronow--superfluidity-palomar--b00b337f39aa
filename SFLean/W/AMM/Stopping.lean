module

public import SFLean.Full.Contrib.AMM.KernelLeaves
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology
namespace SFLean.Full.W.AMM
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (Time)

theorem ExitStopApproximationStatement_holds : ExitStopApproximationStatement := by
  intro z
  have hpow : Tendsto (fun m : ℕ => (2:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hceil := (tendsto_nat_ceil_mul_div_atTop (firstExitStop z).property.1).comp hpow
  have hclamp : Continuous clampTime := by unfold clampTime; fun_prop
  have ht : Tendsto (fun m => gridExitStop m z) atTop (𝓝 (firstExitStop z)) := by
    have h := hclamp.continuousAt.tendsto.comp hceil
    rw [SFLean.Full.W.F2SAN005.clampTime_eq] at h
    convert h using 1
    ext m
    simp only [gridExitStop, Function.comp_apply, mul_comm]
  have hs : Continuous (fun a => stoppedPath z a) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Time × Time => z (clampTime (min p.2.val p.1.val)))
    unfold clampTime
    fun_prop
  have hf : Continuous (fun a => futurePath z a) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Time × Time =>
      z (clampTime (p.1.val+(1-p.1.val)*p.2.val)))
    unfold clampTime
    fun_prop
  exact ⟨ht, hs.continuousAt.tendsto.comp ht, hf.continuousAt.tendsto.comp ht⟩

end SFLean.Full.W.AMM
