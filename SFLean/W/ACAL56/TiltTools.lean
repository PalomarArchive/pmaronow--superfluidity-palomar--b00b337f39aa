module

public import SFLean.Full.Contrib.ACAL.Close
public import SFLean.W.F2TA002.TiltScalar
public import SFLean.W.THW076.Integrability
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL56
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem multiplier_const_mul {g : Geometry} {j : ℕ} {Q : Config j → ℝ}
    (hQ : multiplierValid g j Q) (c : ℝ) :
    multiplierValid g j (fun X => c * Q X) := by
  obtain ⟨hp, hs, ⟨L, hL⟩, ⟨M, hM⟩⟩ := hQ
  refine ⟨?_, ?_, ?_, |c| * M, ?_⟩
  · cases g with
    | container U => trivial
    | torus K =>
      intro z X
      have hh := Complex.ofReal_injective (hp z X)
      simp only [hh]
  · intro π X
    change c * Q (fun i => X (π i)) = c * Q X
    rw [hs π X]
  · exact ⟨_, (lipschitzWith_smul c).comp hL⟩
  · intro X
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM X) (abs_nonneg c)

theorem gradientSq_const_mul {j : ℕ} {Q : Config j → ℝ} {X : Config j}
    (hQ : DifferentiableAt ℝ Q X) (c : ℝ) :
    gradientSq (fun Y => c * Q Y) X = c^2 * gradientSq Q X := by
  simp only [gradientSq, fderiv_const_mul hQ, smul_apply,
    smul_eq_mul, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem tilted_observable_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (G Q : α → ℝ) (hG : Measurable G)
    (_hE : Integrable (fun X => Real.exp (2*G X)) μ)
    (hpos : 0 < ∫ X, Real.exp (2*G X) ∂μ)
    (hi : Integrable (fun X => Q X * Real.exp (2*G X)) μ) :
    Integrable Q (μ.withDensity (fun X => ENNReal.ofReal
      (Real.exp (2*G X) / (∫ Y, Real.exp (2*G Y) ∂μ)))) ∧
    (∫ X, Q X ∂μ.withDensity (fun X => ENNReal.ofReal
      (Real.exp (2*G X) / (∫ Y, Real.exp (2*G Y) ∂μ)))) =
      (∫ X, Q X * Real.exp (2*G X) ∂μ) / (∫ Y, Real.exp (2*G Y) ∂μ) := by
  have hweight : Measurable (fun X => ENNReal.ofReal
      (Real.exp (2*G X) / (∫ Y, Real.exp (2*G Y) ∂μ))) :=
    ENNReal.measurable_ofReal.comp ((hG.const_mul 2).exp.div_const _)
  have hreal (X : α) : (ENNReal.ofReal
      (Real.exp (2*G X) / (∫ Y, Real.exp (2*G Y) ∂μ))).toReal =
      Real.exp (2*G X) / (∫ Y, Real.exp (2*G Y) ∂μ) :=
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hpos.le)
  have heq : (fun X => Real.exp (2*G X) / (∫ Y, Real.exp (2*G Y) ∂μ) * Q X) =
      (fun X => (Q X * Real.exp (2*G X)) / (∫ Y, Real.exp (2*G Y) ∂μ)) := by
    funext X
    ring
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hweight
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [hreal, smul_eq_mul]
    rw [heq]
    exact hi.div_const _
  · rw [integral_withDensity_eq_integral_toReal_smul hweight
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [hreal, smul_eq_mul]
    change (∫ X, (fun X => Real.exp (2*G X) /
      (∫ Y, Real.exp (2*G Y) ∂μ) * Q X) X ∂μ) = _
    rw [heq, integral_div]

theorem expect_gradient_const_mul_le {g : Geometry} {j : ℕ}
    (σ : State g j) (Q : Config j → ℝ) (s c C : ℝ)
    (hs : 0 < s) (hc : 0 ≤ c) (hcs : c ≤ s) (hC : 0 ≤ C)
    (hQ : ∀ X, 0 ≤ Q X)
    (hiQ : Integrable Q (positionLaw σ))
    (higrad : Integrable (gradientSq (fun X => c * Q X)) (positionLaw σ))
    (hgrad : ∀ᵐ X ∂configLaw g j, DifferentiableAt ℝ Q X ∧
      gradientSq Q X ≤ C/s^2 * Q X) :
    expect σ (gradientSq (fun X => c * Q X)) ≤ C * expect σ Q := by
  have hcsq : c^2 ≤ s^2 := (sq_le_sq₀ hc hs.le).mpr hcs
  have hcoeff : c^2 * (C/s^2) ≤ C := by
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hs)]
    nlinarith [mul_le_mul_of_nonneg_left hcsq hC]
  have hac : positionLaw σ ≪ configLaw g j := withDensity_absolutelyContinuous _ _
  have hgrad' := hgrad.filter_mono hac.ae_le
  calc
    _ ≤ ∫ X, C * Q X ∂positionLaw σ := by
      apply integral_mono_ae higrad (hiQ.const_mul C)
      filter_upwards [hgrad'] with X hX
      rw [gradientSq_const_mul hX.1]
      calc
        c^2 * gradientSq Q X ≤ c^2 * (C/s^2 * Q X) :=
          mul_le_mul_of_nonneg_left hX.2 (sq_nonneg c)
        _ ≤ C * Q X := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff (hQ X)
    _ = _ := integral_const_mul _ _

end SFLean.Full.W.ACAL56
