module

public import SFLean.W.AFD3301.PositionKernel
public import SFLean.W.THX006.Ensemble

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD3301
open SFLean.Full.Thermal.Energy

def stateField {g : Geometry} {J : ℕ} (σ : State g J) (c : ℝ)
    (b : Config J → ℝ) (z : Config J × ℕ) : ℂ :=
  (Real.sqrt (c * σ.weight z.2) : ℂ) * (b z.1 : ℂ) * (σ.vector z.2).1 z.1

theorem stateField_measurable {g : Geometry} {J : ℕ} (σ : State g J) (c : ℝ)
    {b : Config J → ℝ} (hb : Measurable b) : StronglyMeasurable (stateField σ c b) := by
  have hs (n : ℕ) : StronglyMeasurable (fun X : Config J => stateField σ c b (X,n)) := by
    simpa only [stateField, Function.comp_def, Pi.mul_def] using
      ((Complex.measurable_ofReal.comp hb).stronglyMeasurable.const_mul
        (Real.sqrt (c * σ.weight n) : ℂ)).mul (Lp.stronglyMeasurable (σ.vector n).1)
  exact (THX006.stronglyMeasurable_countable_family hs).prod_swap

theorem stateField_norm_sq {g : Geometry} {J : ℕ} {σ : State g J}
    (hw : ∀ n, 0 ≤ σ.weight n) {c : ℝ} (hc : 0 ≤ c)
    (b : Config J → ℝ) (X : Config J) (n : ℕ) :
    ‖stateField σ c b (X,n)‖ ^ 2 =
      c * σ.weight n * b X ^ 2 * ‖(σ.vector n).1 X‖ ^ 2 := by
  simp only [stateField, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (mul_nonneg hc (hw n))]

theorem stateField_memLp {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) {c : ℝ} (hc : 0 ≤ c)
    {b : Config J → ℝ} (hb : Measurable b) (hb₁ : ∀ X, b X ^ 2 ≤ 1) :
    MemLp (stateField σ c b) 2 ((configLaw g J).prod Measure.count) := by
  have := THX002.configLaw_sigmaFinite g J
  have hs := stateField_measurable σ c hb
  apply (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr
  apply (integrable_swap_iff (f := fun z : Config J × ℕ => ‖stateField σ c b z‖ ^ 2)).mp
  have hi (n : ℕ) : Integrable (fun X : Config J => ‖stateField σ c b (X,n)‖ ^ 2)
      (configLaw g J) := by
    apply ((THX002.scalar_norm_sq_integrable (σ.vector n).1).const_mul
      (c * σ.weight n)).mono' ((hs.comp_measurable measurable_prodMk_right).norm.pow 2).aestronglyMeasurable
    apply ae_of_all
    intro X
    change ‖‖stateField σ c b (X,n)‖ ^ 2‖ ≤ c * σ.weight n * ‖(σ.vector n).1 X‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), stateField_norm_sq hσ.1 hc]
    nlinarith [mul_nonneg (mul_nonneg hc (hσ.1 n)) (sq_nonneg ‖(σ.vector n).1 X‖),
      mul_le_mul_of_nonneg_left (hb₁ X)
        (mul_nonneg (mul_nonneg hc (hσ.1 n)) (sq_nonneg ‖(σ.vector n).1 X‖))]
  apply THX006.integrable_count_prod (v := fun n X => ‖stateField σ c b (X,n)‖ ^ 2)
    (fun n => ((hs.comp_measurable measurable_prodMk_right).norm.pow 2)) hi
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun X => norm_nonneg _))
    (f := fun n => c * σ.weight n)
  · intro n
    have he : (∫ X, ‖‖stateField σ c b (X,n)‖ ^ 2‖ ∂configLaw g J) =
        ∫ X, ‖stateField σ c b (X,n)‖ ^ 2 ∂configLaw g J := by
      apply integral_congr_ae
      exact ae_of_all _ (fun X => Real.norm_of_nonneg (sq_nonneg _))
    rw [he]
    calc
      _ ≤ ∫ X, c * σ.weight n * ‖(σ.vector n).1 X‖ ^ 2 ∂configLaw g J := by
        apply integral_mono (hi n)
          ((THX002.scalar_norm_sq_integrable (σ.vector n).1).const_mul _)
        intro X
        change ‖stateField σ c b (X,n)‖ ^ 2 ≤ c * σ.weight n * ‖(σ.vector n).1 X‖ ^ 2
        rw [stateField_norm_sq hσ.1 hc]
        nlinarith [mul_le_mul_of_nonneg_left (hb₁ X)
          (mul_nonneg (mul_nonneg hc (hσ.1 n)) (sq_nonneg ‖(σ.vector n).1 X‖))]
      _ = _ := by
        rw [integral_const_mul, THW025.scalar_norm_sq_integral, mul_assoc,
          THW025.weight_mul_norm_sq hσ]
  · exact hσ.2.1.summable.mul_left c

theorem field_rows_memLp {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SigmaFinite ν] {g : Geometry} {J : ℕ}
    {ψ : Config J × Ω → ℂ} (hψ : StronglyMeasurable ψ)
    (h₂ : MemLp ψ 2 ((configLaw g J).prod ν)) :
    ∀ᵐ X ∂configLaw g J, MemLp (fun z => ψ (X,z)) 2 ν := by
  have := THX002.configLaw_sigmaFinite g J
  exact THW008.sliceL2_memLp_ae ν (configLaw g J) hψ.prod_swap
    (h₂.comp_measurePreserving Measure.measurePreserving_swap)

theorem stateField_pair_tsum {g : Geometry} {J : ℕ} {σ : State g J}
    (hw : ∀ n, 0 ≤ σ.weight n) {c : ℝ} (hc : 0 ≤ c)
    (b : Config J → ℝ) (X Y : Config J) :
    (∑' n, stateField σ c b (X,n) * star (stateField σ c b (Y,n))) =
      (c : ℂ) * (b X : ℂ) * stateKernel σ X Y * (b Y : ℂ) := by
  calc
    _ = ∑' n, (c : ℂ) * (b X : ℂ) *
        ((σ.weight n : ℂ) * (σ.vector n).1 X * star ((σ.vector n).1 Y)) * (b Y : ℂ) := by
      apply tsum_congr
      intro n
      have hs : (Real.sqrt (c * σ.weight n) : ℂ) ^ 2 = (c : ℂ) * (σ.weight n : ℂ) := by
        norm_cast
        exact Real.sq_sqrt (mul_nonneg hc (hw n))
      simp only [stateField, RCLike.star_def, map_mul, Complex.conj_ofReal]
      linear_combination ((b X : ℂ) * (σ.vector n).1 X * (b Y : ℂ) *
        (starRingEnd ℂ) ((σ.vector n).1 Y)) * hs
    _ = _ := by rw [tsum_mul_right, tsum_mul_left]; rfl

theorem stateField_kernel {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) {c : ℝ} (hc : 0 ≤ c)
    {b : Config J → ℝ} (hb : Measurable b) (hb₁ : ∀ X, b X ^ 2 ≤ 1) :
    ∀ᵐ X ∂configLaw g J, ∀ᵐ Y ∂configLaw g J,
      fieldKernel (ν := Measure.count) (stateField σ c b) (X,Y) =
        (c : ℂ) * (b X : ℂ) * stateKernel σ X Y * (b Y : ℂ) := by
  have hr := field_rows_memLp (stateField_measurable σ c hb) (stateField_memLp hσ hc hb hb₁)
  filter_upwards [hr] with X hX
  filter_upwards [hr] with Y hY
  have hi : Integrable (fun n => stateField σ c b (X,n) * star (stateField σ c b (Y,n)))
      Measure.count := memLp_one_iff_integrable.mp (hX.mul hY.star)
  unfold fieldKernel
  rw [integral_countable hi]
  simp only [count_real_singleton, one_smul]
  exact stateField_pair_tsum hσ.1 hc b X Y

theorem stateField_test_integral {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g J} (hσ : stateValid r O σ) {c : ℝ} (hc : 0 ≤ c)
    {b : Config J → ℝ} (hb : Measurable b) (hb₁ : ∀ X, b X ^ 2 ≤ 1)
    {f : Config J → ℝ} {C : ℝ} (hf : Measurable f)
    (hf₁ : ∀ X, 0 ≤ f X ∧ f X ≤ C) :
    (∫ z, f z.1 * ‖stateField σ c b z‖ ^ 2 ∂(configLaw g J).prod Measure.count) =
      c * expect σ (fun X => b X ^ 2 * f X) := by
  have := THX002.configLaw_sigmaFinite g J
  have hsp : spectralStateValid σ :=
    ⟨hσ.1, hσ.2.1, fun n hn => (hσ.2.2.1 n hn).2, hσ.2.2.2⟩
  have hi := field_test_integrable (stateField_memLp hsp hc hb hb₁) hf hf₁
  rw [integral_prod_symm _ hi, integral_countable hi.integral_prod_right]
  simp only [count_real_singleton, one_smul]
  have hbound (X : Config J) : |b X ^ 2 * f X| ≤ C := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf₁ X).1)]
    exact (mul_le_mul_of_nonneg_right (hb₁ X) (hf₁ X).1).trans (by simpa using (hf₁ X).2)
  rw [(THW023.StateLawStatement_holds g r J O σ hσ).2
    (fun X => b X ^ 2 * f X) ((hb.pow_const 2).mul hf) ⟨C, hbound⟩ |>.2,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp_rw [stateField_norm_sq hσ.1 hc]
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  funext X
  ring

end SFLean.Full.W.AFD3301
