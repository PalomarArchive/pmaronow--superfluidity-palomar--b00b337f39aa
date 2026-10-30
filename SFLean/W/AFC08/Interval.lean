module

public import SFLean.W.AFC.Basic
public import SFLean.Full.Contrib.AFC.Tests

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AFC08
open SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem interval_tail (hi : IntervalDiameterLawStatement) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hg : ∀ u a y, 0 < u → 0 < a →
      motion u y {z | a < pathDiameter z} ≤ ENNReal.ofReal (C*Real.exp (-c*a^2/u)))
    {u r A l h : ℝ} (hu : 0 < u) (hr : 0 < r) (hA : 0 < A)
    (hl : 0 ≤ l) (hlh : l < h) (hh : h ≤ 1)
    (hv : u*(h-l) ≤ r^2) (y : SFLean.Full.Defs.Paths.R3) :
    motion u y {z | A < diameterOn l h z/r} ≤
      ENNReal.ofReal (C*Real.exp (-c*A^2)) := by
  have hpos : 0 < u*(h-l) := mul_pos hu (sub_pos.mpr hlh)
  have hevent : {z : SinglePath | A < diameterOn l h z/r} =
      (diameterOn l h) ⁻¹' Ioi (A*r) := by
    ext z
    exact lt_div_iff₀ hr
  have heq : motion u y {z | A < diameterOn l h z/r} =
      motion (u*(h-l)) 0 {z | A*r < pathDiameter z} := by
    rw [hevent, ← Measure.map_apply (SFLean.Full.W.AFC.diameterOn_continuous l h).measurable
      measurableSet_Ioi, hi u hu y l h hl hlh hh,
      Measure.map_apply SFLean.Full.W.AFC.pathDiameter_continuous.measurable measurableSet_Ioi]
    rfl
  rw [heq]
  apply (hg _ _ _ hpos (mul_pos hA hr)).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hpos).mpr
  have hmul := mul_le_mul_of_nonpos_left hv
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg A))
  nlinarith only [hmul]

theorem mesh_interval_bounds (q : Parameters) (hm : 0 < halfMesh q)
    (j : Fin (meshCount q)) :
    0 ≤ (j : ℝ)/(meshCount q : ℝ) ∧
    (j : ℝ)/(meshCount q : ℝ) < ((j : ℝ)+1)/(meshCount q : ℝ) ∧
    ((j : ℝ)+1)/(meshCount q : ℝ) ≤ 1 ∧
    delta q*(((j : ℝ)+1)/(meshCount q : ℝ)-(j : ℝ)/(meshCount q : ℝ)) =
      q.t/(halfMesh q : ℝ) := by
  have hmp : (0 : ℝ) < halfMesh q := by exact_mod_cast hm
  have hmc : (meshCount q : ℝ) = 2*(halfMesh q : ℝ) := by
    simp only [meshCount, Nat.cast_mul, Nat.cast_ofNat]
  have hnp : (0 : ℝ) < meshCount q := by rw [hmc]; positivity
  have hj : (j : ℝ)+1 ≤ (meshCount q : ℝ) := by exact_mod_cast j.isLt
  refine ⟨by positivity, div_lt_div_of_pos_right (by linarith) hnp,
    (div_le_one hnp).mpr hj, ?_⟩
  rw [hmc]
  unfold delta
  field_simp
  ring

end SFLean.Full.W.AFC08
