module

public import SFLean.W.MGX085.Domains
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX085
open SFLean.Full.Magnetic

def potentialError (p : Problem) (V : State p → ℝ) (u : Hilbert p) (X : State p) : ℂ :=
  ((V X - p.potential X : ℝ) : ℂ) * u X

theorem potentialError_bound (p : Problem) (hp : Valid p) (V : State p → ℝ)
    (hb : ∀ X, |V X| ≤ p.bound) (u : Hilbert p) (X : State p) :
    ‖potentialError p V u X‖ ≤ (2 * p.bound) * ‖u X‖ := by
  rw [potentialError, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    |V X - p.potential X| ≤ |V X| + |p.potential X| := abs_sub _ _
    _ ≤ 2 * p.bound := by linarith [hb X, hp.2.2.2.2.2.1 X]

theorem potentialError_memLp (p : Problem) (hp : Valid p) (V : State p → ℝ)
    (hm : Measurable V) (hb : ∀ X, |V X| ≤ p.bound) (u : Hilbert p) :
    MemLp (potentialError p V u) 2 (Operators.torusLaw p.N p.M) := by
  apply (Lp.memLp u).of_le_mul
    (((Complex.measurable_ofReal.comp (hm.sub hp.2.2.2.1)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u))
  exact Eventually.of_forall (potentialError_bound p hp V hb u)

def approximationError (p : Problem) (hp : Valid p) (V : ℕ → State p → ℝ)
    (hV : PotentialApproximation p V) (u : Hilbert p) (n : ℕ) : Hilbert p :=
  (potentialError_memLp p hp (V n) (hV.1 n).1.measurable (hV.1 n).2 u).toLp
    (potentialError p (V n) u)

theorem coe_approximationError (p : Problem) (hp : Valid p) (V : ℕ → State p → ℝ)
    (hV : PotentialApproximation p V) (u : Hilbert p) (n : ℕ) :
    approximationError p hp V hV u n =ᵐ[Operators.torusLaw p.N p.M]
      potentialError p (V n) u :=
  MemLp.coeFn_toLp _

theorem norm_sq_integral (p : Problem) (u : Hilbert p) :
    ‖u‖ ^ 2 = ∫ X, ‖u X‖ ^ 2 ∂Operators.torusLaw p.N p.M := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  congr 1
  funext X
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u X)).symm

theorem tendsto_norm_approximationError (p : Problem) (hp : Valid p)
    (V : ℕ → State p → ℝ) (hV : PotentialApproximation p V) (u : Hilbert p) :
    Tendsto (fun n => ‖approximationError p hp V hV u n‖) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun X => ‖potentialError p (V n) u X‖ ^ 2) (Operators.torusLaw p.N p.M) :=
    (potentialError_memLp p hp (V n) (hV.1 n).1.measurable
      (hV.1 n).2 u).aestronglyMeasurable.norm.pow 2
  have hbound : Integrable (fun X => (2 * p.bound) ^ 2 * ‖u X‖ ^ 2)
      (Operators.torusLaw p.N p.M) :=
    ((Lp.memLp u).norm.integrable_sq).const_mul _
  have hdom (n : ℕ) : ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      ‖‖potentialError p (V n) u X‖ ^ 2‖ ≤ (2 * p.bound) ^ 2 * ‖u X‖ ^ 2 := by
    apply Eventually.of_forall
    intro X
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (potentialError_bound p hp (V n) (hV.1 n).2 u X) 2
  have hlim : ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      Tendsto (fun n => ‖potentialError p (V n) u X‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hV.2] with X hX
    have h := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hX.sub_const (p.potential X))).mul_const (u X)).norm.pow 2
    simpa [potentialError] using h
  have hi := tendsto_integral_of_dominated_convergence _ hmeas hbound hdom hlim
  have hsq : Tendsto (fun n => ‖approximationError p hp V hV u n‖ ^ 2)
      atTop (𝓝 0) := by
    have heq (n : ℕ) : ‖approximationError p hp V hV u n‖ ^ 2 =
        ∫ X, ‖potentialError p (V n) u X‖ ^ 2 ∂Operators.torusLaw p.N p.M := by
      rw [norm_sq_integral]
      apply integral_congr_ae
      filter_upwards [coe_approximationError p hp V hV u n] with X hX
      rw [hX]
    simpa only [heq, integral_zero] using hi
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end SFLean.Full.W.MGX085
