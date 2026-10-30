module

public import SFLean.Full.Normal.Vocabulary
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The normalization contraction applies to L² weak derivative fibers, including tie sets. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Operators

/-- Step 2, P:1689: the squared norm removed by normalization is explicit. -/
def FiberProjectionIdentityStatement : Prop :=
  ∀ (L : Length) (φ g : Lp ℝ 2 (singleLaw L)), ‖φ‖ = 1 →
    ‖g - (inner ℝ φ g) • φ‖ ^ 2 = ‖g‖ ^ 2 - (inner ℝ φ g) ^ 2

theorem fiber_projection_identity : FiberProjectionIdentityStatement := by
  intro L φ g hφ
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm g φ, norm_smul,
    Real.norm_eq_abs, hφ, mul_one, sq_abs]
  ring

/-- Step 2, P:1689: the normalization formula is a relation between L² fibers.
It is meaningful for weak derivatives; no pointwise differentiability is required. -/
def FiberNormalizationBoundStatement : Prop :=
  ∀ (L : Length) (m : ℝ) (φ g dφ : Lp ℝ 2 (singleLaw L)), 0 < m → ‖φ‖ = 1 →
    Real.sqrt m • dφ = g - (inner ℝ φ g) • φ → m * ‖dφ‖ ^ 2 ≤ ‖g‖ ^ 2

theorem fiber_normalization_bound : FiberNormalizationBoundStatement := by
  intro L m φ g dφ hm hφ hderiv
  have he := congrArg (fun v : Lp ℝ 2 (singleLaw L) => ‖v‖ ^ 2) hderiv
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg m), mul_pow,
    Real.sq_sqrt hm.le, fiber_projection_identity L φ g hφ] at he
  nlinarith [sq_nonneg (inner ℝ φ g)]

/-- Step 2, P:1689–1694: sum all old-coordinate contraction bounds.
The new-coordinate derivative is a simple scaled derivative and satisfies the same bound. -/
def FiberGradientSumStatement : Prop :=
  ∀ (n : ℕ) (L : Length) (m z C : ℝ) (φ : Lp ℝ 2 (singleLaw L))
    (g dφ : Direction (n + 1) → Lp ℝ 2 (singleLaw L)),
    0 < z → z ≤ m → ‖φ‖ = 1 →
    (∀ p, Real.sqrt m • dφ p =
      g p - (if p.1 = 0 then 0 else inner ℝ φ (g p)) • φ) →
    (∑ p, ‖g p‖ ^ 2) ≤ C → (∑ p, ‖dφ p‖ ^ 2) ≤ C / z

theorem fiber_gradient_sum : FiberGradientSumStatement := by
  intro n L m z C φ g dφ hz hzm hφ hformula hC
  have hm : 0 < m := hz.trans_le hzm
  have hbound : ∀ p, m * ‖dφ p‖ ^ 2 ≤ ‖g p‖ ^ 2 := by
    intro p
    by_cases hp : p.1 = 0
    · have he := congrArg (fun v : Lp ℝ 2 (singleLaw L) => ‖v‖ ^ 2) (hformula p)
      simp only [hp, ↓reduceIte, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg m), mul_pow, Real.sq_sqrt hm.le] at he
      exact he.le
    · apply fiber_normalization_bound L m φ (g p) (dφ p) hm hφ
      simpa only [hp, ↓reduceIte] using hformula p
  apply (le_div_iff₀ hz).2
  calc
    (∑ p, ‖dφ p‖ ^ 2) * z ≤ (∑ p, ‖dφ p‖ ^ 2) * m := by
      exact mul_le_mul_of_nonneg_left hzm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ p, m * ‖dφ p‖ ^ 2 := by rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ p, ‖g p‖ ^ 2 := Finset.sum_le_sum fun p _ => hbound p
    _ ≤ C := hC

end SFLean.Full.Normal
