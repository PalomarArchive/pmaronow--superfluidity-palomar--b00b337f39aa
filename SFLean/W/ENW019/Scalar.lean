module

public import SFLean.Full.Entropy.Relative

@[expose] public section

namespace SFLean.Full.W.ENW019

noncomputable section
open scoped BigOperators ENNReal
open SFLean.Full.Entropy

theorem ofReal_hasSum_le {I : Type*} {f : I → ℝ} {v : ℝ} (hf : HasSum f v)
    (g : I → ℝ≥0∞) (hfg : ∀ i, ENNReal.ofReal (f i) ≤ g i) :
    ENNReal.ofReal v ≤ ∑' i, g i := by
  by_cases hg : ∑' i, g i = ⊤
  · simp [hg]
  · apply (ENNReal.ofReal_le_iff_le_toReal hg).2
    rw [← hf.tsum_eq,
      ENNReal.tsum_toReal_eq (fun i => ENNReal.ne_top_of_tsum_ne_top hg i)]
    exact hf.summable.tsum_le_tsum (fun i =>
      (ENNReal.ofReal_le_iff_le_toReal (ENNReal.ne_top_of_tsum_ne_top hg i)).1 (hfg i))
      (ENNReal.summable_toReal hg)

theorem complex_square_bound {a : ℝ} (ha : 0 < a) (d : ℝ) (x z : ℂ) :
    2 * d * (x * z).re - a * ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 * (d ^ 2 / a) := by
  rw [← mul_div_assoc, le_div_iff₀ ha]
  have hx : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hx, hz, Complex.mul_re]
  nlinarith only [sq_nonneg (a * x.re - d * z.re), sq_nonneg (a * x.im + d * z.im)]

theorem scalar_test_upper (p q t : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < t)
    (x z : ℂ) :
    ENNReal.ofReal (2 * (p - q) * (x * z).re - p * ‖x‖ ^ 2 - t * (q * ‖x‖ ^ 2)) ≤
      ENNReal.ofReal (‖z‖ ^ 2) * scalarResolvent p q t := by
  unfold scalarResolvent
  split_ifs with hzero
  · rcases hzero with ⟨rfl, rfl⟩
    simp
  · have ha : 0 < p + t * q := by
      by_cases hp0 : p = 0
      · have hqpos : 0 < q := lt_of_le_of_ne hq (fun h => hzero ⟨hp0, h.symm⟩)
        simpa only [hp0, zero_add] using mul_pos ht hqpos
      · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hp (Ne.symm hp0)) (mul_nonneg ht.le hq)
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    convert complex_square_bound ha (p - q) x z using 1; ring

end
end SFLean.Full.W.ENW019
