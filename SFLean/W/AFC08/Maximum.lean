module

public import SFLean.W.AFC08.Interval
public import SFLean.W.AFC08.Numerics

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AFC08
open SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem MarginMaximumStatement_holds : SFLean.Full.Contrib.AFC.MarginMaximumStatement := by
  classical
  intro hi hg s hs t a ht _ha
  obtain ⟨C, c, hC, hc, hgauss⟩ := hg
  obtain ⟨D0, hpay⟩ := exponential_payment (c/4) a (by positivity)
  refine ⟨2*(t+1)*C, max 3 D0, by positivity,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro q hqt hα hDen hscale y
  have hD3 : 3 ≤ density q := (le_max_left _ _).trans hDen
  have hD : 0 < density q := by linarith
  have hαp : 0 < q.alpha := by have := hs.1; have := hα.1; linarith
  have hr : 0 < radius q := div_pos hαp hD
  have hδ : 0 < delta q := by unfold delta; rw [hqt]; positivity
  have hA : 0 < density q^(1/12 : ℝ)/2 := by positivity
  have hsq : (density q^(1/12 : ℝ)/2)^2 = density q^(1/6 : ℝ)/4 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hD.le]
    norm_num
  have he (j : Fin (meshCount q)) :
      motion (delta q) y {z | density q^(1/12 : ℝ)/2 < meshOscillation q j z} ≤
        ENNReal.ofReal (C*Real.exp (-(c/4)*density q^(1/6 : ℝ))) := by
    obtain ⟨hl, hlh, hh, htime⟩ := mesh_interval_bounds q hscale.2.1 j
    have hv : delta q*(((j : ℝ)+1)/(meshCount q : ℝ)-
        (j : ℝ)/(meshCount q : ℝ)) ≤ radius q^2 := by
      rw [htime]
      exact hscale.2.2.2.1
    have h := interval_tail hi hC.le hc.le hgauss hδ hr hA hl hlh hh hv y
    change motion (delta q) y {z | density q^(1/12 : ℝ)/2 < meshOscillation q j z} ≤ _ at h
    rw [hsq, show -c*(density q^(1/6 : ℝ)/4) =
      -(c/4)*density q^(1/6 : ℝ) by ring] at h
    exact h
  have hcount : (meshCount q : ℝ) ≤ 2*(t+1)*density q^2 := by
    simpa only [hqt] using mesh_count_bound s hs q hα (by linarith) (by rwa [hqt])
  have hp := hpay (density q) ((le_max_right _ _).trans hDen) hD
  have hcover : {z | marginBad s q 0 z} =
      ⋃ j : Fin (meshCount q), {z | density q^(1/12 : ℝ)/2 < meshOscillation q j z} := by
    ext z
    change (¬∀ j, meshOscillation q j z ≤ density q^(1/12 : ℝ)/2) ↔ _
    simp only [mem_iUnion, mem_ofPred_eq, not_forall, not_le]
  calc
    _ = motion (delta q) y
        (⋃ j : Fin (meshCount q), {z | density q^(1/12 : ℝ)/2 < meshOscillation q j z}) :=
      congrArg (motion (delta q) y) hcover
    _ ≤ ∑ j : Fin (meshCount q), motion (delta q) y
        {z | density q^(1/12 : ℝ)/2 < meshOscillation q j z} :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin (meshCount q),
        ENNReal.ofReal (C*Real.exp (-(c/4)*density q^(1/6 : ℝ))) :=
      Finset.sum_le_sum fun j _ => he j
    _ = ENNReal.ofReal ((meshCount q : ℝ)*C*
        Real.exp (-(c/4)*density q^(1/6 : ℝ))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg (meshCount q)), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2*(t+1)*C)*density q^(-a)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2*(t+1)*density q^2)*C*Real.exp (-(c/4)*density q^(1/6 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount hC.le)
            (Real.exp_pos _).le
        _ = (2*(t+1)*C)*(density q^2*Real.exp (-(c/4)*density q^(1/6 : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end SFLean.Full.W.AFC08
