module

public import SFLean.W.ARW050.ScalarMoments

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARW050
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem amplitude_square (m : ℕ) : amplitude m ^ 2 = (1/4 : ℝ) * (1/2 : ℝ)^m := by
  have hs : ((Real.sqrt 2)⁻¹)^2 = (1/2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold amplitude
  rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul, hs]
  norm_num

theorem amplitude_factor (m : ℕ) :
    (amplitude m / 2)^2 * 2 = (1/8 : ℝ) * (1/2 : ℝ)^m := by
  rw [div_pow, amplitude_square]
  ring

theorem IncrementMomentsStatement_holds : SFLean.Full.Area.IncrementMomentsStatement := by
  intro blocks coarse grid inc mid series areaid mom m
  have hind := detail_chord_independent blocks coarse grid series m
  have heq : (fun ξ => areaIncrement m 0 (seriesPath ξ)) =ᵐ[noise3Law]
      (fun ξ => (amplitude m / 2) • crossSum m ξ) := by
    filter_upwards [inc mid series areaid] with ξ hξ
    exact hξ.2 m
  have hscaled : MemLp (fun ξ => (amplitude m / 2) • crossSum m ξ) 2 noise3Law :=
    (crossSum_memLp m hind mom).const_smul (amplitude m / 2)
  refine ⟨hscaled.ae_eq (Filter.EventuallyEq.symm heq), ?_, ?_⟩
  · calc
      (∫ ξ, areaIncrement m 0 (seriesPath ξ) ∂noise3Law) =
          ∫ ξ, (amplitude m / 2) • crossSum m ξ ∂noise3Law := integral_congr_ae heq
      _ = 0 := by rw [integral_smul, crossSum_mean m hind mom, smul_zero]
  · intro i j
    calc
      (∫ ξ, areaIncrement m 0 (seriesPath ξ) i * areaIncrement m 0 (seriesPath ξ) j
          ∂noise3Law) =
          ∫ ξ, ((amplitude m / 2) * crossSum m ξ i) *
            ((amplitude m / 2) * crossSum m ξ j) ∂noise3Law := by
        apply integral_congr_ae
        filter_upwards [heq] with ξ hξ
        simp only [hξ, PiLp.smul_apply, smul_eq_mul]
      _ = (amplitude m / 2)^2 * ∫ ξ, crossSum m ξ i * crossSum m ξ j ∂noise3Law := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ξ => by ring
      _ = (1/8 : ℝ) * (1/2 : ℝ)^m * delta i j := by
        rw [crossSum_pair m hind mom, ← mul_assoc, amplitude_factor]

end SFLean.Full.W.ARW050
