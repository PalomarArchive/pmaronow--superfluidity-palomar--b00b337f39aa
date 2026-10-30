module

public import SFLean.W.MGX019.Endpoint
public import SFLean.W.ARW017.FreeMomentTransfer

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX019

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem weighted_area_moments (r s : ℝ) (u : R3) :
    let F := fun w : Path => r • singleArea 0 w + s • cross3 u (w oneTime)
    MemLp F 2 wiener3 ∧ (∫ w, F w ∂wiener3) = 0 ∧
      (∫ w, ‖F w‖^2 ∂wiener3) = r^2*(3/4 : ℝ) + s^2*2*‖u‖^2 := by
  let := SFLean.Full.W.ARW019.wiener3_probability
  dsimp only
  have hB := wiener_core.1.2.1
  have hC := endpoint_cross_memLp u
  have hR : Integrable (fun w : Path => r • singleArea 0 w) wiener3 :=
    (hB.const_smul r).integrable (by norm_num)
  have hS : Integrable (fun w : Path => s • cross3 u (w oneTime)) wiener3 :=
    (hC.const_smul s).integrable (by norm_num)
  have hBB : Integrable (fun w : Path => r^2*‖singleArea 0 w‖^2) wiener3 :=
    hB.norm.integrable_sq.const_mul _
  have hBC : Integrable (fun w : Path => (2*r*s)*
      inner ℝ (singleArea 0 w) (cross3 u (w oneTime))) wiener3 :=
    (area_endpoint_cross u).1.const_mul _
  have hCC : Integrable (fun w : Path => s^2*‖cross3 u (w oneTime)‖^2) wiener3 :=
    hC.norm.integrable_sq.const_mul _
  have hsum : Integrable (fun w : Path => r^2*‖singleArea 0 w‖^2 +
      (2*r*s)*inner ℝ (singleArea 0 w) (cross3 u (w oneTime))) wiener3 := hBB.add hBC
  refine ⟨(hB.const_smul r).add (hC.const_smul s), ?_, ?_⟩
  · rw [integral_add hR hS, integral_smul, integral_smul,
      wiener_core.2.1.1, endpoint_cross_mean]
    simp only [smul_zero, add_zero]
  · calc
      _ = ∫ w : Path, (r^2*‖singleArea 0 w‖^2 +
          (2*r*s)*inner ℝ (singleArea 0 w) (cross3 u (w oneTime))) +
          s^2*‖cross3 u (w oneTime)‖^2 ∂wiener3 := by
        apply integral_congr_ae
        exact ae_of_all _ (fun w => by
          dsimp only
          rw [norm_add_sq_real]
          simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_left, real_inner_smul_right]
          ring)
      _ = _ := by
        rw [integral_add hsum hCC, integral_add hBB hBC,
          integral_const_mul, integral_const_mul, integral_const_mul,
          SFLean.Full.W.ARW017.wiener_area_norm_sq hB wiener_core.2.1,
          (area_endpoint_cross u).2, endpoint_cross_square]
        ring

theorem free_reference_area (t : Duration) (X a : R3) :
    (fun w => singleArea a (freePath t X w)) =ᵐ[wiener3]
      (fun w => (2*t.val) • singleArea 0 w +
        (Real.sqrt (2*t.val)/2) • cross3 (X-a) (w oneTime)) := by
  obtain ⟨_, href, _, _, _, _, htransform, _, _⟩ := area_algebra
  have hc : Real.sqrt (2*t.val) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by
    have := t.property
    positivity))
  filter_upwards [wiener_core.1.1] with w hw
  have hfree : converges X (freePath t X w) := by
    have hh := (htransform 0 X (Real.sqrt (2*t.val)) w hc).mpr
      ⟨singleArea 0 w, hw.2 0⟩
    simpa only [smul_zero, zero_add, freePath] using hh
  have hend : freePath t X w oneTime - freePath t X w zeroTime =
      Real.sqrt (2*t.val) • w oneTime := by
    simp only [freePath, affinePath, ContinuousMap.coe_mk, hw.1, smul_zero, zero_add]
    abel
  rw [href X a _ hfree, hend,
    SFLean.Full.W.ARW017.free_area_scaling area_algebra]
  congr 1
  ext i
  fin_cases i <;> simp [cross3, cross_apply] <;> ring

theorem free_area_moments (t : Duration) (X a : R3) :
    let A := fun w => singleArea a (freePath t X w)
    MemLp A 2 wiener3 ∧ Integrable A wiener3 ∧ (∫ w, A w ∂wiener3) = 0 ∧
      Integrable (fun w => ‖A w‖^2) wiener3 ∧
      (∫ w, ‖A w‖^2 ∂wiener3) = 3*t.val^2 + t.val*‖X-a‖^2 := by
  let := SFLean.Full.W.ARW019.wiener3_probability
  dsimp only
  have heq := free_reference_area t X a
  obtain ⟨hmem, hmean, hsq⟩ :=
    weighted_area_moments (2*t.val) (Real.sqrt (2*t.val)/2) (X-a)
  have hA : MemLp (fun w => singleArea a (freePath t X w)) 2 wiener3 :=
    hmem.ae_eq heq.symm
  refine ⟨hA, hA.integrable (by norm_num), (integral_congr_ae heq).trans hmean,
    hA.norm.integrable_sq, ?_⟩
  calc
    _ = ∫ w, ‖(2*t.val) • singleArea 0 w +
        (Real.sqrt (2*t.val)/2) • cross3 (X-a) (w oneTime)‖^2 ∂wiener3 := by
      apply integral_congr_ae
      filter_upwards [heq] with w hw
      rw [hw]
    _ = _ := by
      rw [hsq, div_pow, Real.sq_sqrt (by have := t.property; positivity)]
      ring

end SFLean.Full.W.MGX019
