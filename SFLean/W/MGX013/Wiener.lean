module

public import SFLean.Full.Magnetic.AreaInputs

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.MGX013
open SFLean.Full.Defs.Paths SFLean.Full.Magnetic

theorem noiseLaw_probability : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

theorem wiener_probability : IsProbabilityMeasure wiener := by
  have : IsProbabilityMeasure noiseLaw := noiseLaw_probability
  exact (Measure.isProbabilityMeasure_map_iff measurable_wienerPath.aemeasurable).2
    inferInstance

theorem tent_zeroTime (n : ℕ) (k : Fin (2 ^ n)) : tentMap n k zeroTime = 0 := by
  change tent n k 0 = 0
  simp only [tent, mul_zero, zero_sub, abs_neg]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)]
  apply max_eq_left
  norm_num

theorem level_zeroTime (n : ℕ) (ω : Noise) : level n ω zeroTime = 0 := by
  simp [level, tent_zeroTime]

theorem wienerPath_zeroTime (ω : Noise) : wienerPath ω zeroTime = 0 := by
  by_cases h : Summable (fun n => level n ω)
  · simp only [wienerPath, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      timeMap, ContinuousMap.coe_mk, smul_eq_mul]
    change ω (.inl ()) * 0 + _ = 0
    rw [← ContinuousMap.tsum_apply h]
    simp [level_zeroTime]
  · simp [wienerPath, tsum_eq_zero_of_not_summable h, timeMap, zeroTime]

theorem wiener_start_zero : ∀ᵐ w ∂wiener, w zeroTime = 0 := by
  rw [wiener, ae_map_iff measurable_wienerPath.aemeasurable
    ((isClosed_eq (continuous_eval_const zeroTime) continuous_const).measurableSet)]
  exact Eventually.of_forall wienerPath_zeroTime

theorem coordinateWiener_probability (N : ℕ) :
    IsProbabilityMeasure (coordinateWiener N) := by
  have : IsProbabilityMeasure wiener := wiener_probability
  unfold coordinateWiener
  infer_instance

theorem coordinateWiener_start_zero (N : ℕ) :
    ∀ᵐ w ∂coordinateWiener N, ∀ d, w d zeroTime = 0 := by
  have : IsProbabilityMeasure wiener := wiener_probability
  rw [ae_all_iff]
  intro d
  exact (measurePreserving_eval (fun _ : Direction N => wiener) d).quasiMeasurePreserving.ae
    wiener_start_zero

theorem N2WienerStatement_holds : SFLean.Full.Magnetic.N2WienerStatement := by
  intro N
  exact ⟨coordinateWiener_probability N, coordinateWiener_start_zero N⟩

end SFLean.Full.W.MGX013
