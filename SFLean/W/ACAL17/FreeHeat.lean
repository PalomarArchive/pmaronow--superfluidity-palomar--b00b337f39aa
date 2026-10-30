module

public import SFLean.Full.Contrib.ACAL17.BridgeTrace
public import SFLean.W.ACAL17.Gaussian

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL17
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ACAL17

theorem freeDiagonal_bound (g : Geometry) (s : SFLean.Full.Defs.Paths.Duration) :
    freeDiagonal g s ≤
      ENNReal.ofReal (4 * (zeroMode g + Real.rpow s.val (-3 / 2 : ℝ))) := by
  cases g with
  | torus L =>
      have hL := L.property
      change ENNReal.ofReal ((L.val ^ 3)⁻¹) * SFLean.Full.Normal.freeHeat L s.val ≤ _
      calc
        _ ≤ ENNReal.ofReal ((L.val ^ 3)⁻¹) *
            ENNReal.ofReal (4 * (1 + L.val ^ 3 * Real.rpow s.val (-3 / 2 : ℝ))) := by
          gcongr
          exact freeHeat_bound L s.val s.property
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [zeroMode]
          field_simp [ne_of_gt hL]
  | container U =>
      have hs := s.property
      change ENNReal.ofReal (Real.rpow (4 * Real.pi * s.val) (-3 / 2 : ℝ)) ≤ _
      have hbase : s.val ≤ 4 * Real.pi * s.val := by
        nlinarith [Real.two_le_pi]
      have hb : Real.rpow (4 * Real.pi * s.val) (-3 / 2 : ℝ) ≤
          Real.rpow s.val (-3 / 2 : ℝ) := by
        exact Real.rpow_le_rpow_of_nonpos hs hbase (by norm_num)
      apply ENNReal.ofReal_le_ofReal
      have hn := Real.rpow_nonneg hs.le (-3 / 2 : ℝ)
      dsimp [zeroMode]
      simp only [Real.rpow_eq_pow] at hb ⊢
      linarith

theorem freeDiagonal_ne_top (g : Geometry) (s : SFLean.Full.Defs.Paths.Duration) :
    freeDiagonal g s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (freeDiagonal_bound g s)

theorem zeroMode_nonneg (g : Geometry) : 0 ≤ zeroMode g := by
  cases g with
  | torus L =>
      have hL := L.property
      dsimp [zeroMode]
      positivity
  | container U => exact le_rfl

theorem freeDiagonal_scaled_bound (g : Geometry) (a : ℝ) (ha : 0 < a)
    (t : SFLean.Full.Defs.Paths.Duration) :
    freeDiagonal g ⟨a * t.val, mul_pos ha t.property⟩ ≤
      ENNReal.ofReal ((4 * max 1 (Real.rpow a (-3 / 2 : ℝ))) *
        (zeroMode g + Real.rpow t.val (-3 / 2 : ℝ))) := by
  refine (freeDiagonal_bound g ⟨a * t.val, mul_pos ha t.property⟩).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have ht := Real.rpow_nonneg t.property.le (-3 / 2 : ℝ)
  have hm : 1 ≤ max 1 (Real.rpow a (-3 / 2 : ℝ)) := le_max_left _ _
  have hz := zeroMode_nonneg g
  have he := mul_le_mul_of_nonneg_right hm hz
  have hf := mul_le_mul_of_nonneg_right (le_max_right 1 (Real.rpow a (-3 / 2 : ℝ))) ht
  dsimp only
  rw [Real.rpow_eq_pow, Real.mul_rpow ha.le t.property.le]
  simp only [Real.rpow_eq_pow] at he hf ⊢
  nlinarith

end SFLean.Full.W.ACAL17
