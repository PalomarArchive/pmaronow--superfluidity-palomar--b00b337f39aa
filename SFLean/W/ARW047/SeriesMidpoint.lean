module

public import SFLean.W.ARW047.Tents

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.ARW047
open SFLean.Full.Defs.Paths SFLean.Full.Area

def scalarResidual (m : ℕ) (k : Fin (2 ^ m)) : C(Time, ℝ) →L[ℝ] ℝ :=
  ContinuousMap.evalCLM ℝ (midpointTime m k.val) -
    (1 / 2 : ℝ) • (ContinuousMap.evalCLM ℝ (meshTime m k.val) +
      ContinuousMap.evalCLM ℝ (meshTime m (k.val + 1)))

theorem scalarResidual_apply (m : ℕ) (k : Fin (2 ^ m)) (f : C(Time, ℝ)) :
    scalarResidual m k f = f (midpointTime m k.val) -
      (1 / 2 : ℝ) * (f (meshTime m k.val) + f (meshTime m (k.val + 1))) := rfl

theorem scalarResidual_timeMap (m : ℕ) (k : Fin (2 ^ m)) :
    scalarResidual m k timeMap = 0 := by
  rw [scalarResidual_apply]
  change (meshTime (m + 1) (2 * k.val + 1)).val -
    (1 / 2 : ℝ) * ((meshTime m k.val).val + (meshTime m (k.val + 1)).val) = 0
  have hk : k.val + 1 ≤ 2 ^ m := k.isLt
  have hmid : 2 * k.val + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  rw [meshTime_val _ _ hmid, meshTime_val _ _ (by omega), meshTime_val _ _ hk, pow_succ]
  push_cast
  field_simp
  ring

theorem scalarResidual_tent_current (m : ℕ) (j k : Fin (2 ^ m)) :
    scalarResidual m k (tentMap m j) = if j = k then 1 else 0 := by
  rw [scalarResidual_apply]
  change tent m j (midpointTime m k.val).val -
    (1 / 2 : ℝ) * (tent m j (meshTime m k.val).val +
      tent m j (meshTime m (k.val + 1)).val) = _
  rw [tent_midpoint_peak, tent_grid_zero _ _ _ _ le_rfl (by omega),
    tent_grid_zero _ _ _ _ le_rfl k.isLt]
  ring

theorem scalarResidual_tent_other (n m : ℕ) (j : Fin (2 ^ n)) (k : Fin (2 ^ m))
    (hn : n ≠ m) : scalarResidual m k (tentMap n j) = 0 := by
  rw [scalarResidual_apply]
  change tent n j (midpointTime m k.val).val -
    (1 / 2 : ℝ) * (tent n j (meshTime m k.val).val +
      tent n j (meshTime m (k.val + 1)).val) = 0
  rcases lt_or_gt_of_ne hn with h | h
  · rw [tent_midpoint_lower _ _ _ _ h]
    ring
  · have hmid : 2 * k.val + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := k.isLt; omega
    rw [midpointTime, tent_grid_zero _ _ _ _ h hmid,
      tent_grid_zero _ _ _ _ (by omega) (by have := k.isLt; omega),
      tent_grid_zero _ _ _ _ (by omega) k.isLt]
    ring

theorem scalarResidual_level (n m : ℕ) (ω : Noise) (k : Fin (2 ^ m)) :
    scalarResidual m k (level n ω) =
      if n = m then amplitude m * ω (.inr ⟨m, k⟩) else 0 := by
  classical
  simp only [level, map_smul, map_sum, smul_eq_mul]
  by_cases hn : n = m
  · subst n
    simp only [scalarResidual_tent_current, ite_true]
    simp
  · simp only [hn, ite_false, scalarResidual_tent_other _ _ _ _ hn, mul_zero,
      Finset.sum_const_zero]

theorem scalarResidual_wienerPath (m : ℕ) (ω : Noise) (k : Fin (2 ^ m))
    (hω : Summable (fun n => level n ω)) :
    scalarResidual m k (wienerPath ω) = amplitude m * ω (.inr ⟨m, k⟩) := by
  rw [wienerPath, map_add, map_smul, scalarResidual_timeMap, smul_zero, zero_add,
    (scalarResidual m k).map_tsum hω]
  simp [scalarResidual_level]

theorem SeriesMidpointStatement_holds : SFLean.Full.Area.SeriesMidpointStatement := by
  intro hseries
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  have hcoords : ∀ᵐ ξ ∂noise3Law, ∀ i : Fin 3, Summable (fun n => level n (ξ i)) := by
    apply ae_all_iff.2
    intro i
    exact (measurePreserving_eval (fun _ : Fin 3 => noiseLaw) i).quasiMeasurePreserving.ae
      hseries.2.1
  filter_upwards [hcoords] with ξ hξ
  intro m k
  exact PiLp.ext (fun i => scalarResidual_wienerPath m (ξ i) k (hξ i))

end SFLean.Full.W.ARW047
