module

public import SFLean.Full.Thermal.Spatial.QuantumLeaves
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW076

open Thermal.Energy Thermal.Spatial

theorem gradientSq_measurable {j : ℕ} (G : Config j → ℝ) :
    Measurable (gradientSq G) := by
  unfold gradientSq
  exact Finset.measurable_sum _
    (fun p _ => (measurable_fderiv_apply_const ℝ G _).norm.pow_const 2)

theorem gradientSq_nonneg {j : ℕ} (G : Config j → ℝ) (X : Config j) :
    0 ≤ gradientSq G X := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem gradientSq_le {j : ℕ} {G : Config j → ℝ} {L : NNReal}
    (hL : LipschitzWith L G) (X : Config j) :
    gradientSq G X ≤ Fintype.card (Direction j) * (L : ℝ)^2 := by
  calc
    _ ≤ ∑ _ : Direction j, (L : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro p _
      apply (sq_le_sq₀ (norm_nonneg _) L.coe_nonneg).mpr
      calc
        _ ≤ ‖fderiv ℝ G X‖ * ‖Pi.single p.1 (Pi.single p.2 (1 : ℝ))‖ :=
          (fderiv ℝ G X).le_opNorm _
        _ ≤ L := by
          simpa only [Pi.norm_single, norm_one, mul_one] using
            norm_fderiv_le_of_lipschitz ℝ hL
    _ = _ := by simp

theorem bounded_weight_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (u : Lp ℂ 2 μ) {w : α → ℝ} {B : ℝ}
    (hw : Measurable w) (hB : ∀ X, |w X| ≤ B) :
    Integrable (fun X => w X * ‖u X‖^2) μ := by
  exact ((Lp.memLp u).integrable_norm_pow (by norm_num)).bdd_mul
    hw.aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using hB X)

theorem gradient_error_integrable {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Scalar g j) :
    Integrable (fun X => gradientSq G X * Real.exp (2*G X) * ‖u X‖^2)
      (configLaw g j) := by
  obtain ⟨_, _, ⟨L, hL⟩, M, hM⟩ := hG
  apply bounded_weight_integrable u
    ((gradientSq_measurable G).mul ((hL.continuous.measurable.const_mul 2).exp))
    (B := (Fintype.card (Direction j) : ℝ) * (L : ℝ)^2 * Real.exp (2*M))
  intro X
  simp only [Pi.mul_apply]
  rw [abs_of_nonneg (mul_nonneg (gradientSq_nonneg G X) (Real.exp_pos _).le)]
  apply mul_le_mul (gradientSq_le hL X)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM X))
      (by norm_num))) (Real.exp_pos _).le
  positivity

end SFLean.Full.W.THW076
