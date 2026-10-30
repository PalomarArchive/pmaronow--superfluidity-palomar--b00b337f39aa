module

public import SFLean.Full.Thermal.Energy.Foundations
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW023

open SFLean.Full.Thermal.Energy

theorem scalar_norm_sq_integral {g : Geometry} {j : ℕ} (u : Scalar g j) :
    (∫ X, ‖u X‖ ^ 2 ∂configLaw g j) = ‖u‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re]
  · congr 1
    ext X
    simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]
  · exact L2.integrable_inner u u

def componentLaw {g : Geometry} {j : ℕ} (σ : State g j) (k : ℕ) : Measure (Config j) :=
  (configLaw g j).withDensity
    (fun X => ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖ ^ 2))

theorem component_density_measurable {g : Geometry} {j : ℕ} (σ : State g j) (k : ℕ) :
    Measurable (fun X => ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖ ^ 2)) :=
  (measurable_const.mul ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2)).ennreal_ofReal

theorem positionLaw_eq_sum {g : Geometry} {j : ℕ} (σ : State g j) :
    positionLaw σ = Measure.sum (componentLaw σ) := by
  unfold positionLaw componentLaw
  rw [← withDensity_tsum (component_density_measurable σ)]
  congr 1
  ext X
  exact (Pi.tsum_apply
    (f := fun k X => ENNReal.ofReal (σ.weight k * ‖(σ.vector k).1 X‖ ^ 2))
    (x := X) (Pi.summable.2 fun _ => ENNReal.summable)).symm

theorem componentLaw_mass {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    (σ : State g j) (hσ : stateValid r O σ) (k : ℕ) :
    componentLaw σ k univ = ENNReal.ofReal (σ.weight k) := by
  rw [componentLaw, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (((Lp.memLp _).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _)
    (ae_of_all _ (fun X => mul_nonneg (hσ.1 k) (sq_nonneg _))),
    integral_const_mul, scalar_norm_sq_integral]
  by_cases hk : 0 < σ.weight k
  · rw [(hσ.2.2.1 k hk).2, one_pow, mul_one]
  · rw [le_antisymm (le_of_not_gt hk) (hσ.1 k), zero_mul]

theorem positionLaw_probability {g : Geometry} {j : ℕ} {r : ℝ} {O : Set Point}
    (σ : State g j) (hσ : stateValid r O σ) : IsProbabilityMeasure (positionLaw σ) := by
  constructor
  rw [positionLaw_eq_sum, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [componentLaw_mass σ hσ]
  rw [← ENNReal.ofReal_tsum_of_nonneg hσ.1 hσ.2.1.summable, hσ.2.1.tsum_eq]
  simp

theorem componentLaw_integral {g : Geometry} {j : ℕ} (σ : State g j) (k : ℕ)
    (hk : 0 ≤ σ.weight k) (f : Config j → ℝ)
    (_hf : Integrable (fun X => f X * ‖(σ.vector k).1 X‖ ^ 2) (configLaw g j)) :
    (∫ X, f X ∂componentLaw σ k) =
      σ.weight k * ∫ X, f X * ‖(σ.vector k).1 X‖ ^ 2 ∂configLaw g j := by
  rw [componentLaw, integral_withDensity_eq_integral_toReal_smul
    (component_density_measurable σ k) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg hk (sq_nonneg _)), smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  ext X
  ring

theorem StateLawStatement_holds : SFLean.Full.Thermal.Energy.StateLawStatement := by
  intro g r j O σ hσ
  have hprob : IsProbabilityMeasure (positionLaw σ) := positionLaw_probability σ hσ
  refine ⟨hprob, ?_⟩
  intro f hf hbound
  obtain ⟨C, hC⟩ := hbound
  have hfint : Integrable f (positionLaw σ) :=
    (integrable_const C).mono' hf.aestronglyMeasurable
      (ae_of_all _ (fun X => by simpa only [Real.norm_eq_abs] using hC X))
  refine ⟨hfint, ?_⟩
  unfold expect
  rw [positionLaw_eq_sum] at hfint ⊢
  rw [integral_sum_measure hfint]
  apply tsum_congr
  intro k
  apply componentLaw_integral σ k (hσ.1 k) f
  exact ((Lp.memLp _).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).bdd_mul
    hf.aestronglyMeasurable
    (ae_of_all _ (fun X => by simpa only [Real.norm_eq_abs] using hC X))

end SFLean.Full.W.THW023
