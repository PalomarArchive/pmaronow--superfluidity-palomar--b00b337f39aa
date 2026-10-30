module

public import SFLean.Full.Slabs.Refinements
public import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.SLW045

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem tent_zero (n : ℕ) (k : Fin (2^n)) : tent n k 0 = 0 := by
  have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  simp only [tent, mul_zero, zero_sub, abs_neg]
  rw [abs_of_nonneg (by positivity), max_eq_left]
  linarith

theorem tent_one (n : ℕ) (k : Fin (2^n)) : tent n k 1 = 0 := by
  have hk : (k.val : ℝ) + 1 ≤ (2 : ℝ)^n := by exact_mod_cast k.isLt
  have hp : (2 : ℝ)^(n+1) = 2 * (2 : ℝ)^n := by ring
  unfold tent
  rw [mul_one, abs_of_nonneg (by nlinarith), max_eq_left]
  nlinarith

theorem bridge_endpoints (ω : Noise) : bridge ω zeroTime = 0 ∧ bridge ω oneTime = 0 := by
  have hw : wienerPath ω zeroTime = 0 := by
    have hs : (∑' n, level n ω) zeroTime = 0 := by
      by_cases h : Summable (fun n => level n ω)
      · change (ContinuousMap.evalCLM ℝ zeroTime) (∑' n, level n ω) = 0
        rw [(ContinuousMap.evalCLM ℝ zeroTime).map_tsum h]
        simp [level, tentMap, zeroTime, tent_zero]
      · rw [tsum_eq_zero_of_not_summable h]
        rfl
    simpa [wienerPath, timeMap, zeroTime] using hs
  constructor
  · change wienerPath ω zeroTime - wienerPath ω oneTime * (zeroTime : ℝ) = 0
    rw [hw]
    simp [zeroTime]
  · change wienerPath ω oneTime - wienerPath ω oneTime * (oneTime : ℝ) = 0
    simp [oneTime]

theorem euclideanPaths_endpoints (N : ℕ) (β : Duration) (Y Z : Start N)
    (ω : Direction N → Noise) :
    euclideanPaths N β Y Z ω zeroTime = Y ∧ euclideanPaths N β Y Z ω oneTime = Z := by
  constructor
  · ext i c
    change Y i c + (zeroTime : ℝ) * (Z i c - Y i c) +
      Real.sqrt (2 * β.val) * bridge (ω (i,c)) zeroTime = Y i c
    rw [(bridge_endpoints (ω (i,c))).1]
    simp [zeroTime]
  · ext i c
    change Y i c + (oneTime : ℝ) * (Z i c - Y i c) +
      Real.sqrt (2 * β.val) * bridge (ω (i,c)) oneTime = Z i c
    rw [(bridge_endpoints (ω (i,c))).2]
    simp [oneTime]

theorem euclideanBridge_endpoints (N : ℕ) (β : Duration) (Y Z : Start N) :
    ∀ᵐ x ∂euclideanBridge N β Y Z, x zeroTime = Y ∧ x oneTime = Z := by
  apply Measure.ae_smul_measure
  apply (ae_map_iff (measurable_euclideanPaths N β Y Z).aemeasurable
    ((isClosed_eq (by fun_prop) continuous_const).measurableSet.inter
      (isClosed_eq (by fun_prop) continuous_const).measurableSet)).2
  exact Filter.Eventually.of_forall (euclideanPaths_endpoints N β Y Z)

theorem project_representative (N : ℕ) (L : Length) (Y : Configuration N L) :
    projectConfiguration N L (representative N L Y) = Y := by
  ext i c
  exact (QuotientAddGroup.equivIcoMod L.property 0).symm_apply_apply (Y i c)

theorem project_liftedEndpoint (N : ℕ) (L : Length) (Y : Start N) (k : Sector N) :
    projectConfiguration N L (liftedEndpoint N L Y k) = projectConfiguration N L Y := by
  ext i c
  change ((Y i c + L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = (Y i c : AddCircle L.val)
  rw [AddCircle.coe_add]
  have hz : ((L.val * (k i c : ℝ) : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k i c, by simp [zsmul_eq_mul, mul_comm]⟩
  rw [hz, add_zero]

theorem torusBridge_endpoints (N : ℕ) (L : Length) (β : Duration)
    (Y Z : Configuration N L) :
    ∀ᵐ x ∂torusBridge N L β (representative N L Y) (representative N L Z),
      x zeroTime = Y ∧ x oneTime = Z := by
  apply Measure.ae_sum_iff.mpr
  intro k
  have hm : Measurable (projectedPath N L) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath N × Time =>
      projectConfiguration N L (p.1 p.2))
    unfold projectConfiguration project
    fun_prop
  apply (ae_map_iff hm.aemeasurable
    ((isClosed_eq (by fun_prop) continuous_const).measurableSet.inter
      (isClosed_eq (by fun_prop) continuous_const).measurableSet)).2
  filter_upwards [euclideanBridge_endpoints N β (representative N L Y)
    (liftedEndpoint N L (representative N L Z) k)] with x hx
  change projectConfiguration N L (x zeroTime) = Y ∧
    projectConfiguration N L (x oneTime) = Z
  rw [hx.1, hx.2, project_representative, project_liftedEndpoint, project_representative]
  exact ⟨rfl, rfl⟩

theorem euclideanBridge_sfinite (N : ℕ) (β : Duration) (Y Z : Start N) :
    SFinite (euclideanBridge N β Y Z) := by
  unfold euclideanBridge normalizedEuclideanBridge independentNoise noiseLaw
  infer_instance

theorem torusBridge_sfinite (N : ℕ) (L : Length) (β : Duration) (Y Z : Start N) :
    SFinite (torusBridge N L β Y Z) := by
  unfold torusBridge
  have h (k : Sector N) : SFinite (euclideanBridge N β Y (liftedEndpoint N L Z k)) :=
    euclideanBridge_sfinite N β Y _
  infer_instance

end SFLean.Full.W.SLW045
