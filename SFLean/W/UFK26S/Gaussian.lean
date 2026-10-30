module

public import SFLean.W.UFK26S.BridgeTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK26S

open Contrib.BHYP Contrib.HFKA

def gaussianPrefactor (ι : Type) [Fintype ι] (t : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(Fintype.card ι : ℝ) / 2)

theorem gaussianPrefactor_nonneg (ι : Type) [Fintype ι] {t : ℝ} (ht : 0 < t) :
    0 ≤ gaussianPrefactor ι t := by
  unfold gaussianPrefactor
  exact Real.rpow_nonneg (by positivity) _

theorem gaussianDensity_radial {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    gaussianDensity ι (fun _ => 1) t x y =
      gaussianPrefactor ι t.val * Real.exp (-‖y - x‖^2 / (4 * t.val)) := by
  have ht := t.property
  have hp : 0 ≤ 4 * Real.pi * t.val := by positivity
  have he : (Real.rpow (4 * Real.pi * t.val) (-1 / 2 : ℝ)) ^ Fintype.card ι =
      gaussianPrefactor ι t.val := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul_natCast hp]
    unfold gaussianPrefactor
    congr 1
    ring
  simp only [gaussianDensity, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, he, ← Real.exp_sum]
  congr 1
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]

theorem gaussianDensity_le_prefactor {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : Defs.Paths.Duration) (x y : Euclidean ι) :
    gaussianDensity ι (fun _ => 1) t x y ≤ gaussianPrefactor ι t.val := by
  rw [gaussianDensity_radial]
  apply mul_le_of_le_one_right (gaussianPrefactor_nonneg ι t.property)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by linarith [t.property]))

theorem gaussianDensity_le_far {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : Defs.Paths.Duration) (x y : Euclidean ι) {r : ℝ} (hr : 0 ≤ r)
    (hxy : r ≤ ‖x - y‖) :
    gaussianDensity ι (fun _ => 1) t x y ≤
      gaussianPrefactor ι t.val * Real.exp (-(r^2 / 4) / t.val) := by
  rw [gaussianDensity_radial]
  apply mul_le_mul_of_nonneg_left _ (gaussianPrefactor_nonneg ι t.property)
  apply Real.exp_le_exp.mpr
  have hs : r^2 ≤ ‖y - x‖^2 := by
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ hr hxy 2
  have ht : 0 < t.val := t.property
  have hh := div_le_div_of_nonneg_right hs (by linarith : 0 ≤ 4 * t.val)
  calc
    -‖y - x‖^2 / (4 * t.val) ≤ -r^2 / (4 * t.val) := by
      simpa only [neg_div] using neg_le_neg hh
    _ = -(r^2 / 4) / t.val := by ring

theorem gaussianPrefactor_exp_tendsto (ι : Type) [Fintype ι]
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (bufferTime n)⁻¹ * gaussianPrefactor ι (bufferTime n) *
      Real.exp (-c / bufferTime n)) atTop (𝓝 0) := by
  let d : ℝ := (Fintype.card ι : ℝ) / 2
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h := (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d + 1) c hc).comp hn).const_mul
    ((4 * Real.pi) ^ (-d)))
  have he (n : ℕ) :
      (bufferTime n)⁻¹ * gaussianPrefactor ι (bufferTime n) *
        Real.exp (-c / bufferTime n) =
      (4 * Real.pi) ^ (-d) *
        (((n : ℝ) + 1) ^ (d + 1) * Real.exp (-c * ((n : ℝ) + 1))) := by
    have hnp : 0 < (n : ℝ) + 1 := by positivity
    have hpower : ((n : ℝ) + 1)⁻¹ ^ (-d) = ((n : ℝ) + 1) ^ d := by
      rw [← Real.rpow_neg_eq_inv_rpow, neg_neg]
    simp only [bufferTime, inv_inv, gaussianPrefactor]
    rw [show -(Fintype.card ι : ℝ) / 2 = -d by dsimp [d]; ring]
    change ((n : ℝ) + 1) * (4 * Real.pi * ((n : ℝ) + 1)⁻¹) ^ (-d) *
      Real.exp (-c / ((n : ℝ) + 1)⁻¹) = _
    rw [Real.mul_rpow (by positivity) (by positivity), hpower,
      Real.rpow_add hnp, Real.rpow_one, div_inv_eq_mul]
    ring
  simpa only [Function.comp_def, ← he, mul_zero] using h

end SFLean.Full.W.UFK26S
