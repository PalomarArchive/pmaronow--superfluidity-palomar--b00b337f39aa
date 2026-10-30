module

public import SFLean.Full.Winding.ScalingEasy

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.W.PATH035
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem FiniteScalingStatement_holds : FiniteScalingStatement := by
  intro hmain htails N L a β lam hstd _hlam hbound k
  let s : ℝ := Real.sqrt (L k).val
  let q : ℝ := (β k).val * N k / (L k).val ^ 3
  have hs : 0 < s := Real.sqrt_pos.mpr (L k).property
  have hs2 : s ^ 2 = (L k).val := Real.sq_sqrt (L k).property.le
  have hL : (L k).val ≠ 0 := (L k).property.ne'
  have hN : 0 < (N k : ℝ) := by exact_mod_cast (hstd k).1
  have hq : 0 < q := div_pos (mul_pos (β k).property hN) (pow_pos (L k).property _)
  obtain ⟨_, _, hmgf, _, _⟩ := hmain (N k) (L k) a (β k) (hstd k)
  constructor
  · intro t
    have he : (β k).val * N k * ‖s⁻¹ • t‖ ^ 2 / (L k).val ^ 2 = q * ‖t‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, hs2]
      dsimp [q]
      field_simp
    have hb := (hmgf (s⁻¹ • t)).2.2.1
    change laplace (bose (N k) (L k) a (β k)) (fun x => s⁻¹ • winding (N k) (L k) x) t ≤ _
    rw [laplace_smul]
    apply hb.trans
    change ENNReal.ofReal (Real.exp ((β k).val * N k * ‖s⁻¹ • t‖ ^ 2 / (L k).val ^ 2)) ≤ _
    rw [he]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (hbound k) (sq_nonneg _)))
  · intro u hu r hr
    have hb := (htails (N k) (L k) a (β k) (hstd k) u hu).1 (r*s) (mul_nonneg hr hs.le)
    have hevent : {x | r ≤ |inner ℝ u (scaledWinding (N k) (L k) s⁻¹ x)|} =
        {x | r*s ≤ |directional (N k) (L k) u x|} := by
      ext x
      simp only [mem_ofPred_eq, scaledWinding, real_inner_smul_right, abs_mul, abs_inv,
        abs_of_pos hs, directional]
      rw [mul_comm s⁻¹, ← div_eq_mul_inv, le_div_iff₀ hs]
    change (bose (N k) (L k) a (β k))
      {x | r ≤ |inner ℝ u (scaledWinding (N k) (L k) s⁻¹ x)|} ≤ _
    rw [hevent]
    apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply Real.exp_le_exp.mpr
    have he : -(r*s)^2 / (2 * sigmaSq (N k) (L k) (β k)) = -(r^2 / (4*q)) := by
      rw [mul_pow, hs2]
      dsimp [sigmaSq, q]
      field_simp
      ring
    rw [he]
    simpa only [neg_div] using (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg r)
      (mul_pos (by norm_num : (0 : ℝ) < 4) hq)
      (mul_le_mul_of_nonneg_left (hbound k) (by norm_num : (0 : ℝ) ≤ 4))))

end SFLean.Full.W.PATH035
