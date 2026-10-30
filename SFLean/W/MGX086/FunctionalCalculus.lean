module

public import SFLean.Full.Magnetic.PotentialNodes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

/-! Strong convergence through continuous real functional calculus on contractions. -/

noncomputable section

open Filter Set
open scoped Topology

namespace SFLean.Full.W.MGX086

section Contractions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem tendsto_apply_contractions
    (R : ℕ → H →L[ℂ] H) (R₀ : H →L[ℂ] H)
    (hR : ∀ x, Tendsto (fun n => R n x) atTop (𝓝 (R₀ x)))
    (hbound : ∀ n, ‖R n‖ ≤ 1) (x : ℕ → H) (x₀ : H)
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => R n (x n)) atTop (𝓝 (R₀ x₀)) := by
  have herr : Tendsto (fun n => R n (x n - x₀)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (by simpa using (hx.sub_const x₀).norm)
    calc
      ‖R n (x n - x₀)‖ ≤ ‖R n‖ * ‖x n - x₀‖ := (R n).le_opNorm _
      _ ≤ 1 * ‖x n - x₀‖ := mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _)
      _ = ‖x n - x₀‖ := one_mul _
  simpa only [map_sub, sub_add_cancel, zero_add] using herr.add (hR x₀)

theorem tendsto_pow_contractions
    (R : ℕ → H →L[ℂ] H) (R₀ : H →L[ℂ] H)
    (hR : ∀ x, Tendsto (fun n => R n x) atTop (𝓝 (R₀ x)))
    (hbound : ∀ n, ‖R n‖ ≤ 1) (k : ℕ) (x : H) :
    Tendsto (fun n => (R n ^ k) x) atTop (𝓝 ((R₀ ^ k) x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa only [pow_succ', mul_apply_eq_comp] using
      tendsto_apply_contractions R R₀ hR hbound _ _ ih

theorem tendsto_realCfc_polynomial [CompleteSpace H]
    (R : ℕ → H →L[ℂ] H) (R₀ : H →L[ℂ] H)
    (hself : ∀ n, IsSelfAdjoint (R n)) (hself₀ : IsSelfAdjoint R₀)
    (hR : ∀ x, Tendsto (fun n => R n x) atTop (𝓝 (R₀ x)))
    (hbound : ∀ n, ‖R n‖ ≤ 1) (q : Polynomial ℝ) (x : H) :
    Tendsto (fun n => Magnetic.realCfc q.eval (R n) x) atTop
      (𝓝 (Magnetic.realCfc q.eval R₀ x)) := by
  let _ := Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)
  change Tendsto (fun n => cfc (p := IsSelfAdjoint) q.eval (R n) x) atTop
    (𝓝 (cfc (p := IsSelfAdjoint) q.eval R₀ x))
  simp only [cfc_polynomial q _ (hself _), cfc_polynomial q _ hself₀]
  induction q using Polynomial.induction_on' with
  | add q s hq hs => simpa only [map_add, add_apply] using hq.add hs
  | monomial k a =>
    simpa only [Polynomial.aeval_monomial, mul_apply_eq_comp, Function.comp_def] using
      ((algebraMap ℝ (H →L[ℂ] H) a).continuous.tendsto _).comp
        (tendsto_pow_contractions R R₀ hR hbound k x)

theorem norm_realCfc_sub_polynomial_le [CompleteSpace H]
    (R : H →L[ℂ] H) (hself : IsSelfAdjoint R) (hbound : ‖R‖ ≤ 1)
    (g : ℝ → ℝ) (hg : Continuous g) (q : Polynomial ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (happrox : ∀ r ∈ Icc (-1 : ℝ) 1, |q.eval r - g r| ≤ δ) :
    ‖Magnetic.realCfc q.eval R - Magnetic.realCfc g R‖ ≤ δ := by
  let _ := Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)
  change ‖cfc (p := IsSelfAdjoint) q.eval R - cfc (p := IsSelfAdjoint) g R‖ ≤ δ
  rw [← cfc_sub q.eval g R q.continuous.continuousOn hg.continuousOn]
  apply norm_cfc_le hδ
  intro r hr
  have hrbound : |r| ≤ 1 :=
    (IsometricContinuousFunctionalCalculus.norm_spectrum_le R hr hself).trans hbound
  exact happrox r (abs_le.mp hrbound)

theorem tendsto_realCfc_contractions [CompleteSpace H]
    (R : ℕ → H →L[ℂ] H) (R₀ : H →L[ℂ] H)
    (hself : ∀ n, IsSelfAdjoint (R n)) (hself₀ : IsSelfAdjoint R₀)
    (hR : ∀ x, Tendsto (fun n => R n x) atTop (𝓝 (R₀ x)))
    (hbound : ∀ n, ‖R n‖ ≤ 1) (hbound₀ : ‖R₀‖ ≤ 1)
    (g : ℝ → ℝ) (hg : Continuous g) (x : H) :
    Tendsto (fun n => Magnetic.realCfc g (R n) x) atTop
      (𝓝 (Magnetic.realCfc g R₀ x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / (3 * (‖x‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ * (3 * (‖x‖ + 1)) = ε := by
    exact div_mul_cancel₀ _ (by positivity)
  have hδx : δ * ‖x‖ < ε / 3 := by nlinarith
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g
    hg.continuousOn δ hδ
  have herror (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : ‖A‖ ≤ 1) :
      dist (Magnetic.realCfc q.eval A x) (Magnetic.realCfc g A x) ≤ δ * ‖x‖ := by
    rw [dist_eq_norm, ← sub_apply]
    exact ((Magnetic.realCfc q.eval A - Magnetic.realCfc g A).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right
        (norm_realCfc_sub_polynomial_le A hA hB g hg q δ hδ.le
          (fun r hr => (hq r hr).le)) (norm_nonneg x))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_realCfc_polynomial R R₀ hself hself₀ hR hbound q x) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  calc
    dist (Magnetic.realCfc g (R n) x) (Magnetic.realCfc g R₀ x) ≤
        dist (Magnetic.realCfc g (R n) x) (Magnetic.realCfc q.eval (R n) x) +
        dist (Magnetic.realCfc q.eval (R n) x) (Magnetic.realCfc q.eval R₀ x) +
        dist (Magnetic.realCfc q.eval R₀ x) (Magnetic.realCfc g R₀ x) :=
      dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm (Magnetic.realCfc g (R n) x)]
      linarith [herror (R n) (hself n) (hbound n), herror R₀ hself₀ hbound₀, hN n hn]

end Contractions

theorem N15FunctionalCalculusLimitStatement_holds :
    SFLean.Full.Magnetic.N15FunctionalCalculusLimitStatement := by
  intro p _ V _ hR hspec hspec₀ t _ f
  have hg : Continuous (Magnetic.heatScalar t) := by
    unfold Magnetic.heatScalar
    exact continuous_const.mul
      ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.div_const t))
  have h := tendsto_realCfc_contractions (H := Magnetic.Hilbert p)
    (fun n => Magnetic.resolvent (Magnetic.withPotential p (V n))) (Magnetic.resolvent p)
    (fun n => ContinuousLinearMap.IsPositive.isSelfAdjoint
      (E := Magnetic.Hilbert p) (hspec n).1) hspec₀.1.isSelfAdjoint hR
    (fun n => (hspec n).2.1) hspec₀.2.1 (Magnetic.heatScalar t) hg f
  change Tendsto
    (fun n => (Real.exp (Magnetic.shift p * t) : ℂ) •
      Magnetic.realCfc (Magnetic.heatScalar t)
        (Magnetic.resolvent (Magnetic.withPotential p (V n))) f) atTop
    (𝓝 ((Real.exp (Magnetic.shift p * t) : ℂ) •
      Magnetic.realCfc (Magnetic.heatScalar t) (Magnetic.resolvent p) f))
  exact h.const_smul _

end SFLean.Full.W.MGX086
