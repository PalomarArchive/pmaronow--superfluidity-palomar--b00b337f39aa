module

public import SFLean.W.AFD3301.StateField

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID212
open SFLean.Full.Thermal.Energy

variable {g : Geometry} {j : ℕ} {ρ : State g j}

theorem ensemble_field_memLp (hw : ∀ n, 0 ≤ ρ.weight n)
    (hm : Summable (fun n => ρ.weight n * ‖(ρ.vector n).1‖ ^ 2)) :
    MemLp (AFD3301.stateField ρ 1 (fun _ => 1)) 2
      ((configLaw g j).prod Measure.count) := by
  have := THX002.configLaw_sigmaFinite g j
  have hs := AFD3301.stateField_measurable ρ 1 (measurable_const : Measurable (fun _ => (1 : ℝ)))
  apply (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr
  apply (integrable_swap_iff
    (f := fun z : Config j × ℕ => ‖AFD3301.stateField ρ 1 (fun _ => 1) z‖ ^ 2)).mp
  have he (X : Config j) (n : ℕ) :
      ‖AFD3301.stateField ρ 1 (fun _ => 1) (X,n)‖ ^ 2 =
        ρ.weight n * ‖(ρ.vector n).1 X‖ ^ 2 := by
    simpa only [one_mul, one_pow, mul_one] using
      AFD3301.stateField_norm_sq hw (show (0 : ℝ) ≤ 1 by norm_num) (fun _ => 1) X n
  apply THX006.integrable_count_prod
    (v := fun n X => ‖AFD3301.stateField ρ 1 (fun _ => 1) (X,n)‖ ^ 2)
  · intro n
    exact (hs.comp_measurable measurable_prodMk_right).norm.pow 2
  · intro n
    simp_rw [he]
    exact (THX002.scalar_norm_sq_integrable (ρ.vector n).1).const_mul _
  · simp only [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [he, integral_const_mul, THW025.scalar_norm_sq_integral] using hm

theorem ensemble_field_kernel (hw : ∀ n, 0 ≤ ρ.weight n)
    (hm : Summable (fun n => ρ.weight n * ‖(ρ.vector n).1‖ ^ 2)) :
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      AFD3301.fieldKernel (ν := Measure.count)
        (AFD3301.stateField ρ 1 (fun _ => 1)) (X,Y) = stateKernel ρ X Y := by
  have hr := AFD3301.field_rows_memLp
    (AFD3301.stateField_measurable ρ 1 measurable_const) (ensemble_field_memLp hw hm)
  filter_upwards [hr] with X hX
  filter_upwards [hr] with Y hY
  have hi : Integrable (fun n => AFD3301.stateField ρ 1 (fun _ => 1) (X,n) *
      star (AFD3301.stateField ρ 1 (fun _ => 1) (Y,n))) Measure.count :=
    memLp_one_iff_integrable.mp (hX.mul hY.star)
  unfold AFD3301.fieldKernel
  rw [integral_countable hi]
  simp only [count_real_singleton, one_smul]
  simpa only [Complex.ofReal_one, one_mul, mul_one] using
    AFD3301.stateField_pair_tsum hw (show (0 : ℝ) ≤ 1 by norm_num) (fun _ => 1) X Y

theorem ensemble_position_mass (hw : ∀ n, 0 ≤ ρ.weight n)
    (hm : Summable (fun n => ρ.weight n * ‖(ρ.vector n).1‖ ^ 2))
    (s : Set (Config j)) (hs : MeasurableSet s) :
    positionLaw ρ s = ENNReal.ofReal
      (∫ z, s.indicator (fun _ => (1 : ℝ)) z.1 *
        ‖AFD3301.stateField ρ 1 (fun _ => 1) z‖ ^ 2
        ∂(configLaw g j).prod Measure.count) := by
  have := THX002.configLaw_sigmaFinite g j
  have hf : Measurable (s.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hs
  have hb (X : Config j) : 0 ≤ s.indicator (fun _ => (1 : ℝ)) X ∧
      s.indicator (fun _ => (1 : ℝ)) X ≤ 1 := by
    by_cases hX : X ∈ s <;> simp [hX]
  have hψ := AFD3301.stateField_measurable ρ 1
    (measurable_const : Measurable (fun _ => (1 : ℝ)))
  have hi := AFD3301.field_test_integrable (ensemble_field_memLp hw hm) hf hb
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (fun z => mul_nonneg (hb z.1).1 (sq_nonneg _)))]
  have hd : AEMeasurable (fun z : Config j × ℕ => ENNReal.ofReal
      (s.indicator (fun _ => (1 : ℝ)) z.1 *
        ‖AFD3301.stateField ρ 1 (fun _ => 1) z‖ ^ 2))
      ((configLaw g j).prod Measure.count) :=
    ((hf.comp measurable_fst).mul (hψ.measurable.norm.pow_const 2)).ennreal_ofReal.aemeasurable
  rw [lintegral_prod _ hd]
  rw [positionLaw, withDensity_apply _ hs, ← lintegral_indicator hs]
  apply lintegral_congr
  intro X
  rw [lintegral_count]
  by_cases hX : X ∈ s
  · simp only [indicator_of_mem hX, one_mul]
    apply tsum_congr
    intro n
    congr 1
    simpa only [one_mul, one_pow, mul_one] using
      (AFD3301.stateField_norm_sq hw (show (0 : ℝ) ≤ 1 by norm_num)
        (fun _ => 1) X n).symm
  · simp [hX]

end SFLean.Full.W.RESID212
