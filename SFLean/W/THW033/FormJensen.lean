module

public import SFLean.Full.Thermal.Energy.Frame
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section

open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW033

theorem exp_weighted_sum_le (a x : ℕ → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hmass : HasSum a 1)
    (hmean : Summable (fun k => a k * x k)) :
    ENNReal.ofReal (Real.exp (∑' k, a k * x k)) ≤
      ∑' k, ENNReal.ofReal (a k * Real.exp (x k)) := by
  by_cases hfinite : (∑' k, ENNReal.ofReal (a k * Real.exp (x k))) = ⊤
  · rw [hfinite]
    exact le_top
  have hheat : Summable (fun k => a k * Real.exp (x k)) := by
    have h := ENNReal.summable_toReal hfinite
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (ha _) (Real.exp_nonneg _))] using h
  let m : ℝ := ∑' k, a k * x k
  let lower : ℕ → ℝ := fun k =>
    Real.exp m * (a k + (a k * x k - a k * m))
  have hlower : HasSum lower (Real.exp m) := by
    have h := (hmass.add (hmean.hasSum.sub (hmass.mul_right m))).mul_left (Real.exp m)
    simp only [one_mul] at h
    change HasSum lower (Real.exp m * (1 + (m - m))) at h
    simpa only [sub_self, add_zero, mul_one] using h
  have hpoint : ∀ k, lower k ≤ a k * Real.exp (x k) := by
    intro k
    calc
      lower k = (Real.exp m * a k) * (x k - m + 1) := by dsimp [lower]; ring
      _ ≤ (Real.exp m * a k) * Real.exp (x k - m) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
          (mul_nonneg (Real.exp_nonneg _) (ha k))
      _ = a k * Real.exp (x k) := by
        rw [mul_right_comm, ← Real.exp_add]
        rw [show m + (x k - m) = x k by ring, mul_comm]
  have hle : Real.exp m ≤ ∑' k, a k * Real.exp (x k) := by
    rw [← hlower.tsum_eq]
    exact hlower.summable.tsum_le_tsum hpoint hheat
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (ha k) (Real.exp_nonneg _)) hheat)

theorem FormJensenStatement_holds : SFLean.Full.Thermal.Energy.FormJensenStatement := by
  intro g j D q e v _ _ hspectral T _ u hu hnorm
  obtain ⟨hmass, henergy, hform⟩ := hspectral u hu hnorm
  have hmean : Summable (fun k => ‖inner ℂ (v k).1 u.1‖ ^ 2 * (-e k / T)) := by
    convert henergy.mul_left (-1 / T) using 1
    ext k
    ring
  have hsum : (∑' k, ‖inner ℂ (v k).1 u.1‖ ^ 2 * (-e k / T)) = -q u / T := by
    calc
      _ = ∑' k, (-1 / T) * (e k * ‖inner ℂ (v k).1 u.1‖ ^ 2) := by
        congr 1
        ext k
        ring
      _ = (-1 / T) * q u := by rw [henergy.tsum_mul_left, hform]
      _ = -q u / T := by ring
  have h :=
    exp_weighted_sum_le (fun k => ‖inner ℂ (v k).1 u.1‖ ^ 2)
      (fun k => -e k / T) (fun k => sq_nonneg _) hmass hmean
  rw [hsum] at h
  simpa only [mul_comm] using h

end SFLean.Full.W.THW033
