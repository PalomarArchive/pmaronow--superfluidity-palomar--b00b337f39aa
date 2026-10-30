module

public import SFLean.W.THX006.Ensemble
public import SFLean.W.THX002.KernelPair

@[expose] public section

noncomputable section

open Classical Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace SFLean.Full.W.ACAL20

open SFLean.Full.Thermal.Energy

theorem diagonal_count_integrable {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    Integrable (fun z : ℕ × Config j => σ.weight z.1 * ‖(σ.vector z.1).1 z.2‖ ^ 2)
      (Measure.count.prod (configLaw g j)) := by
  let := THW008.configLaw_sigmaFinite g j
  apply THX006.integrable_count_prod
    (v := fun n X => σ.weight n * ‖(σ.vector n).1 X‖ ^ 2)
  · intro n
    exact (((Lp.stronglyMeasurable (σ.vector n).1).norm).pow 2).const_mul _
  · intro n
    exact (THX002.scalar_norm_sq_integrable (σ.vector n).1).const_mul _
  · simpa only [Real.norm_of_nonneg (mul_nonneg (hσ.1 _) (sq_nonneg _)),
      integral_const_mul, THW025.scalar_norm_sq_integral,
      THW025.weight_mul_norm_sq hσ] using hσ.2.1.summable

theorem diagonal_summable_ae {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    ∀ᵐ X ∂configLaw g j, Summable (fun n => σ.weight n * ‖(σ.vector n).1 X‖ ^ 2) := by
  let := THW008.configLaw_sigmaFinite g j
  filter_upwards [(diagonal_count_integrable hσ).prod_left_ae] with X hX
  have hh := integrable_count_iff.mp hX
  simpa only [Real.norm_of_nonneg (mul_nonneg (hσ.1 _) (sq_nonneg _))] using hh

theorem diagonal_integrable {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) :
    Integrable (fun X => ∑' n, σ.weight n * ‖(σ.vector n).1 X‖ ^ 2) (configLaw g j) := by
  let := THW008.configLaw_sigmaFinite g j
  apply (diagonal_count_integrable hσ).integral_prod_right.congr
  filter_upwards [(diagonal_count_integrable hσ).prod_left_ae] with X hX
  simpa using integral_countable hX

theorem kernel_norm_le_diagonals (w : ℕ → ℝ) (a b : ℕ → ℂ)
    (hw : ∀ n, 0 ≤ w n) (ha : Summable (fun n => w n * ‖a n‖ ^ 2))
    (hb : Summable (fun n => w n * ‖b n‖ ^ 2)) :
    ‖∑' n, (w n : ℂ) * a n * star (b n)‖ ≤
      ((∑' n, w n * ‖a n‖ ^ 2) + ∑' n, w n * ‖b n‖ ^ 2) / 2 := by
  have hm (n : ℕ) : ‖(w n : ℂ) * a n * star (b n)‖ ≤
      (w n * ‖a n‖ ^ 2 + w n * ‖b n‖ ^ 2) / 2 := by
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw n)]
    have h := mul_nonneg (hw n) (sq_nonneg (‖a n‖ - ‖b n‖))
    nlinarith
  have hs := (ha.add hb).div_const 2
  have hn : Summable (fun n => ‖(w n : ℂ) * a n * star (b n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm hs
  calc
    _ ≤ ∑' n, ‖(w n : ℂ) * a n * star (b n)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, (w n * ‖a n‖ ^ 2 + w n * ‖b n‖ ^ 2) / 2 := hn.tsum_le_tsum hm hs
    _ = _ := by rw [tsum_div_const, ha.tsum_add hb]

theorem retained_kernel_integrable {g : Geometry} {i j : ℕ} (hi : i ≤ j)
    {σ : State g j} (hσ : spectralStateValid σ) :
    ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
      Integrable (fun Z => stateKernel σ (joinConfig hi X Z) (joinConfig hi Y Z))
        (configLaw g (j-i)) := by
  let := THW008.configLaw_sigmaFinite g i
  let := THW008.configLaw_sigmaFinite g (j-i)
  have hd : Integrable (fun z : Config i × Config (j-i) =>
      ∑' n, σ.weight n * ‖(σ.vector n).1 (joinConfig hi z.1 z.2)‖ ^ 2)
      ((configLaw g i).prod (configLaw g (j-i))) :=
    (THW008.joinConfig_measurePreserving g hi).integrable_comp_of_integrable
      (diagonal_integrable hσ)
  have hs : ∀ᵐ X ∂configLaw g i, ∀ᵐ Z ∂configLaw g (j-i),
      Summable (fun n => σ.weight n * ‖(σ.vector n).1 (joinConfig hi X Z)‖ ^ 2) :=
    Measure.ae_ae_of_ae_prod
    ((THW008.joinConfig_measurePreserving g hi).quasiMeasurePreserving.ae
      (diagonal_summable_ae hσ))
  filter_upwards [hd.prod_right_ae, hs] with X hiX hsX
  filter_upwards [hd.prod_right_ae, hs] with Y hiY hsY
  have hmeas : Measurable
      (fun Z => stateKernel σ (joinConfig hi X Z) (joinConfig hi Y Z)) := by
    have hX : Continuous (fun Z : Config (j-i) => joinConfig hi X Z) :=
      (THW008.joinConfig_continuous hi).comp (continuous_const.prodMk continuous_id)
    have hY : Continuous (fun Z : Config (j-i) => joinConfig hi Y Z) :=
      (THW008.joinConfig_continuous hi).comp (continuous_const.prodMk continuous_id)
    have hcomp := (THX002.stateKernel_measurable σ).comp (hX.prodMk hY).measurable
    simpa only [Function.comp_def] using hcomp
  apply ((hiX.add hiY).div_const 2).mono' hmeas.aestronglyMeasurable
  filter_upwards [hsX, hsY] with Z hZX hZY
  exact kernel_norm_le_diagonals σ.weight
    (fun n => (σ.vector n).1 (joinConfig hi X Z))
    (fun n => (σ.vector n).1 (joinConfig hi Y Z)) hσ.1 hZX hZY

end SFLean.Full.W.ACAL20
