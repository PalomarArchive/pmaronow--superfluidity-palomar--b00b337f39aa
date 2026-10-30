module

public import SFLean.W.ACAL40.Approximation
public import SFLean.W.THW039.L2

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace SFLean.Full.W.ACAL40
open Thermal.Energy Thermal.Spatial
open SFLean.Full.W.THW076

theorem bounded_multiplier_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℂ} {g : α → ℂ}
    (hf : ∀ n, MemLp (f n) ∞ μ) (hg : MemLp g ∞ μ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n, ∀ᵐ X ∂μ, ‖f n X‖ ≤ C)
    (hl : ∀ᵐ X ∂μ, Tendsto (fun n => f n X) atTop (𝓝 (g X))) (u : Lp ℂ 2 μ) :
    Tendsto (fun n => OAI.L2Multiplier.clm (f n) (hf n) u) atTop
      (𝓝 (OAI.L2Multiplier.clm g hg u)) := by
  apply SFLean.Full.W.THW039.dominated_toLp_tendsto
    (hf := fun n => (hf n).mul (Lp.memLp u))
    (hg := hg.mul (Lp.memLp u)) (hb := (Lp.memLp u).const_smul C)
  · intro n
    filter_upwards [hb n] with X hX
    simp only [Pi.mul_apply, Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
  · filter_upwards [hl] with X hX
    exact hX.mul_const (u X)

theorem expOnScalar_tendsto {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Scalar g j) :
    Tendsto (fun n => expOnScalar (smoothApproximation_valid hG n) u) atTop
      (𝓝 (expOnScalar hG u)) := by
  obtain ⟨K, hK⟩ := hG.2.2.1
  obtain ⟨M, hM⟩ := hG.2.2.2
  apply bounded_multiplier_tendsto
    (fun n => exp_memLp_top (smoothApproximation_valid hG n)) (exp_memLp_top hG)
    (C := Real.exp M) (Real.exp_pos _).le _ _ u
  · intro n
    apply Eventually.of_forall
    intro X
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      (smoothApproximation_bound hK.continuous hM n X))
  · apply Eventually.of_forall
    intro X
    exact (Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (smoothApproximation_tendsto hG X))

theorem exponential_derivative_bound {j : ℕ} {G : Config j → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K G) {M : ℝ} (hM : ∀ X, |G X| ≤ M)
    (q : Direction j) (X : Config j) :
    ‖((Real.exp (G X) * fderiv ℝ G X (Pi.single q.1 (Pi.single q.2 1)) : ℝ) : ℂ)‖ ≤
      Real.exp M * K := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    ← Real.norm_eq_abs]
  apply mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hM X)))
    _ (norm_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ‖fderiv ℝ G X‖ * ‖Pi.single q.1 (Pi.single q.2 (1 : ℝ))‖ :=
      (fderiv ℝ G X).le_opNorm _
    _ ≤ K := by
      simpa only [Pi.norm_single, norm_one, mul_one] using norm_fderiv_le_of_lipschitz ℝ hK

theorem expDerivativeScalar_tendsto {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (q : Direction j) (u : Scalar g j) :
    Tendsto (fun n => expDerivativeScalar (smoothApproximation_valid hG n) q u) atTop
      (𝓝 (expDerivativeScalar hG q u)) := by
  obtain ⟨K, hK⟩ := hG.2.2.1
  obtain ⟨M, hM⟩ := hG.2.2.2
  apply bounded_multiplier_tendsto
    (fun n => exp_derivative_memLp_top (smoothApproximation_valid hG n) q)
    (exp_derivative_memLp_top hG q) (C := Real.exp M * K)
    (mul_nonneg (Real.exp_pos _).le K.coe_nonneg) _ _ u
  · intro n
    exact Eventually.of_forall (exponential_derivative_bound
      (smoothApproximation_lipschitz hK n) (smoothApproximation_bound hK.continuous hM n) q)
  · filter_upwards [smoothApproximation_derivative_tendsto hG
      (Pi.single q.1 (Pi.single q.2 1))] with X hX
    exact (Complex.continuous_ofReal.tendsto _).comp
      (((Real.continuous_exp.tendsto _).comp (smoothApproximation_tendsto hG X)).mul hX)

theorem expOnJet_tendsto {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u : Jet g j) :
    Tendsto (fun n => expOnJet (smoothApproximation_valid hG n) u) atTop
      (𝓝 (expOnJet hG u)) := by
  apply Tendsto.prodMk_nhds
  · exact expOnScalar_tendsto hG u.1
  · apply tendsto_pi_nhds.mpr
    intro q
    exact (expOnScalar_tendsto hG (u.2 q)).add (expDerivativeScalar_tendsto hG q u.1)

end SFLean.Full.W.ACAL40
