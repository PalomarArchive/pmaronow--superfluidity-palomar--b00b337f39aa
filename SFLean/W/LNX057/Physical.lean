module

public import SFLean.Full.NCRI.PhysicalNodes
public import SFLean.W.PATH004.EndpointBound
public import SFLean.W.PATH006.AreaGeometry
public import SFLean.W.PATH007.AreaBorel

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.LNX057

open SFLean.Full.NCRI

theorem AxisMultiplierBoundStatement_holds : SFLean.Full.NCRI.AxisMultiplierBoundStatement := by
  intro Ω L a N n x₀ _hΩ hn hR X hX
  have hpoint (j : Fin N) : ‖X j - L.val • x₀‖ ≤ L.val * radius Ω x₀ := by
    obtain ⟨y, hy, hj⟩ := hX.1 j
    rw [← hj, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos L.property]
    exact mul_le_mul_of_nonneg_left (hR y hy) L.property.le
  have hterm (j : Fin N) :
      ‖SFLean.Full.Defs.Paths.cross3 n (X j - L.val • x₀)‖ ^ 2 ≤
        L.val ^ 2 * radius Ω x₀ ^ 2 := by
    have hb : ‖SFLean.Full.Defs.Paths.cross3 n (X j - L.val • x₀)‖ ≤
        L.val * radius Ω x₀ := by
      calc
        _ ≤ ‖n‖ * ‖X j - L.val • x₀‖ := SFLean.Full.W.PATH004.norm_cross3_le _ _
        _ = ‖X j - L.val • x₀‖ := by rw [hn, one_mul]
        _ ≤ L.val * radius Ω x₀ := hpoint j
    calc
      _ ≤ (L.val * radius Ω x₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := mul_pow _ _ _
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  · unfold axisMultiplier
    calc
      _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin N, L.val ^ 2 * radius Ω x₀ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hterm j)) (by norm_num)
      _ = _ := by simp; ring

theorem AreaMeasurableStatement_holds : SFLean.Full.NCRI.AreaMeasurableStatement := by
  intro N
  exact SFLean.Full.W.PATH006.measurable_area
    SFLean.Full.W.PATH007.AreaBorelStatement_holds N 0

end SFLean.Full.W.LNX057
