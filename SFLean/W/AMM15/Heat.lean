module

public import SFLean.Full.Contrib.AMM.KernelLeaves
public import SFLean.W.F2SAN009.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM15
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

def heatCoefficient : ℝ :=
  (8 * Real.pi) ^ (-3 / 2 : ℝ) / ((24 * Real.pi) ^ (-3 / 2 : ℝ)) ^ 3

theorem heatCoefficient_pos : 0 < heatCoefficient := by
  unfold heatCoefficient
  positivity

theorem tsum_cube_le {ι : Type*} (f : ι → ℝ≥0∞) :
    (∑' i, f i ^ 3) ≤ (∑' i, f i) ^ 3 := by
  calc
    _ ≤ ∑' i, f i * (∑' i, f i) ^ 2 := by
      apply ENNReal.tsum_le_tsum
      intro i
      simpa only [pow_succ, mul_comm] using
        mul_le_mul_right (pow_le_pow_left' (ENNReal.le_tsum i) 2) (f i)
    _ = _ := by rw [ENNReal.tsum_mul_right]; ring

theorem heatDensity_scale (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (v : R3) :
    heatDensity (duration (a*t)) v =
      (4*Real.pi*a)^(-3/2 : ℝ) * t^(-3/2 : ℝ) *
        Real.exp (-‖v‖^2/(4*a*t)) := by
  have hd : (duration (a*t)).val = a*t := by simp [duration, mul_pos ha ht]
  unfold heatDensity
  rw [Real.rpow_eq_pow, hd, show 4*Real.pi*(a*t) = (4*Real.pi*a)*t by ring,
    Real.mul_rpow (by positivity) ht.le]
  congr 2
  ring

theorem heatDensity_cube (t : ℝ) (ht : 0 < t) (v : R3) :
    (t^(-3/2 : ℝ))^2 * heatDensity (duration (2*t)) v =
      heatCoefficient * (heatDensity (duration (6*t)) v)^3 := by
  rw [heatDensity_scale 2 t (by norm_num) ht,
    heatDensity_scale 6 t (by norm_num) ht]
  have he : (Real.exp (-‖v‖^2/(4*6*t)))^3 =
      Real.exp (-‖v‖^2/(4*2*t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [mul_pow, mul_pow, he]
  have hb : ((24*Real.pi)^(-3/2 : ℝ))^3 ≠ 0 := by positivity
  unfold heatCoefficient
  norm_num only at *
  field_simp
  <;> ring

theorem freeBridge_cube (g : Geometry) (t : ℝ) (ht : 0 < t) (y z : R3) :
    ENNReal.ofReal ((t^(-3/2 : ℝ))^2) *
      freeBridge g 1 (2*t) (fun _ => y) (fun _ => z) univ ≤
    ENNReal.ofReal heatCoefficient *
      (freeBridge g 1 (6*t) (fun _ => y) (fun _ => z) univ)^3 := by
  have hpoint (v : R3) :
      ENNReal.ofReal ((t^(-3/2 : ℝ))^2) *
          ENNReal.ofReal (heatDensity (duration (2*t)) v) =
        ENNReal.ofReal heatCoefficient *
          ENNReal.ofReal (heatDensity (duration (6*t)) v)^3 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), heatDensity_cube t ht,
      ENNReal.ofReal_mul heatCoefficient_pos.le, ENNReal.ofReal_pow (by
        have hp := (duration (6*t)).property
        unfold heatDensity
        rw [Real.rpow_eq_pow]
        positivity)]
  cases g with
  | container U =>
    simpa only [freeBridge, F2SAN009.euclideanBridge_mass, endpointWeight,
      Fin.prod_univ_one] using (hpoint (z-y)).le
  | torus L =>
    simp only [freeBridge, Measure.sum_apply _ MeasurableSet.univ,
      F2SAN009.euclideanBridge_mass, endpointWeight, Fin.prod_univ_one]
    rw [← ENNReal.tsum_mul_left]
    simp_rw [hpoint]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tsum_cube_le _) _

end SFLean.Full.W.AMM15
