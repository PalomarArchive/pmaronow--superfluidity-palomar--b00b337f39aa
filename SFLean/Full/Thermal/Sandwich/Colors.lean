module

public import SFLean.Full.Thermal.Sandwich.Definitions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-! Finite labelled colors are actual direct sums of allowed configuration spaces. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace SFLean.Full.Thermal.Sandwich

abbrev Configuration (X : Type*) (N : ℕ) := Fin N → X
abbrev Assignment (N C : ℕ) := Fin N → Option (Fin C)

structure ColorGeometry (X : Type*) [MeasurableSpace X] (N C : ℕ) where
  law : Measure (Configuration X N)
  originalRegion : Set X
  pairAllowed : X → X → Prop
  region : Fin C → Set X
  cutoff : Fin C → X → ℝ
  weight : Fin C → ℝ
  gap : Fin C → ℝ

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

def originalAllowed (B : ColorGeometry X N C) : Set (Configuration X N) :=
  {x | (∀ i, x i ∈ B.originalRegion) ∧
    ∀ i j, i ≠ j → B.pairAllowed (x i) (x j)}

def colorAllowed (B : ColorGeometry X N C) (σ : Assignment N C) : Set (Configuration X N) :=
  {x | (∀ i, σ i = none → x i ∈ B.originalRegion) ∧
    (∀ i j, i ≠ j → σ i = none → σ j = none → B.pairAllowed (x i) (x j)) ∧
    ∀ i n, σ i = some n → x i ∈ B.region n}

abbrev OriginalLabelled (B : ColorGeometry X N C) :=
  Lp ℂ 2 (B.law.restrict (originalAllowed B))

abbrev ColoredLabelled (B : ColorGeometry X N C) :=
  PiLp 2 (fun σ : Assignment N C => Lp ℂ 2 (B.law.restrict (colorAllowed B σ)))

def colorWeight (B : ColorGeometry X N C) (x : X) : ℝ :=
  1 + ∑ n, B.weight n * B.cutoff n x ^ 2

def colorLog (B : ColorGeometry X N C) (x : X) : ℝ :=
  (1 / 2 : ℝ) * Real.log (colorWeight B x)

def totalColorLog (B : ColorGeometry X N C) (x : Configuration X N) : ℝ :=
  ∑ i, colorLog B (x i)

def colorAmplitude (B : ColorGeometry X N C) (σ : Assignment N C)
    (x : Configuration X N) : ℝ :=
  ∏ i, match σ i with
    | none => 1
    | some n => Real.sqrt (B.weight n) * B.cutoff n (x i)

def zeroOriginal (B : ColorGeometry X N C) (f : OriginalLabelled B)
    (x : Configuration X N) : ℂ := by
  classical
  exact if x ∈ originalAllowed B then f x else 0

def ColorBounds (B : ColorGeometry X N C) : Prop :=
  (∀ n, 0 ≤ B.weight n) ∧ (∀ n, Measurable (B.cutoff n)) ∧
    (∀ n, ∃ R : ℝ, ∀ x, |B.cutoff n x| ≤ R) ∧
    (∀ n x, x ∉ B.region n → B.cutoff n x = 0) ∧
    MeasurableSet (originalAllowed B) ∧ ∀ σ, MeasurableSet (colorAllowed B σ)

def ColorMapFormula (B : ColorGeometry X N C)
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) : Prop :=
  ∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
    (V f σ) x = (colorAmplitude B σ x : ℂ) * zeroOriginal B f x

def ColorMultiplierFormula (B : ColorGeometry X N C)
    (A : ColoredLabelled B →L[ℂ] ColoredLabelled B) : Prop :=
  ∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
    (A f σ) x = (totalColorLog B x : ℂ) * (f σ) x

def ExponentialColorFormula (B : ColorGeometry X N C)
    (A : ColoredLabelled B →L[ℂ] ColoredLabelled B) : Prop :=
  ∀ (t : ℝ) f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
    (multiplier A t f σ) x = (Real.exp (t * totalColorLog B x) : ℂ) * (f σ) x

def NormalizedColorFormula (B : ColorGeometry X N C)
    (U : OriginalLabelled B →ₗᵢ[ℂ] ColoredLabelled B) : Prop :=
  ∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
    (U f σ) x = (Real.exp (-totalColorLog B x) * colorAmplitude B σ x : ℝ) *
      zeroOriginal B f x

def ScalarColorNormalizationStatement (B : ColorGeometry X N C) : Prop :=
  (∀ n, 0 ≤ B.weight n) → ∀ x : X,
    0 < colorWeight B x ∧ 0 ≤ colorLog B x ∧
      Real.exp (2 * colorLog B x) = colorWeight B x

def SquaredColorNormStatement (B : ColorGeometry X N C) : Prop :=
  (∀ n, 0 ≤ B.weight n) → ∀ x : Configuration X N,
    (∑ σ : Assignment N C, colorAmplitude B σ x ^ 2) = Real.exp (2 * totalColorLog B x)

def LabelledColorMapStatement (B : ColorGeometry X N C) : Prop :=
  ColorBounds B → ∃ V : OriginalLabelled B →L[ℂ] ColoredLabelled B, ColorMapFormula B V

def ColorNormalizationOperatorStatement (B : ColorGeometry X N C) : Prop :=
  ColorBounds B → ∃ A : ColoredLabelled B →L[ℂ] ColoredLabelled B,
    A.IsSymmetric ∧ ColorMultiplierFormula B A

def ExponentialColorMultiplierStatement (B : ColorGeometry X N C) : Prop :=
  ColorBounds B → ∀ A : ColoredLabelled B →L[ℂ] ColoredLabelled B,
    ColorMultiplierFormula B A → ExponentialColorFormula B A

def NormalizedColorIsometryStatement (B : ColorGeometry X N C) : Prop :=
  SquaredColorNormStatement B → ColorBounds B →
    ∀ (V : OriginalLabelled B →L[ℂ] ColoredLabelled B)
      (A : ColoredLabelled B →L[ℂ] ColoredLabelled B),
      ColorMapFormula B V → ExponentialColorFormula B A →
        ∃ U : OriginalLabelled B →ₗᵢ[ℂ] ColoredLabelled B,
          NormalizedColorFormula B U ∧ V = (multiplier A 1).comp U.toContinuousLinearMap

def FiniteColorConstructionStatement (B : ColorGeometry X N C) : Prop :=
  ColorBounds B → ∃ (V : OriginalLabelled B →L[ℂ] ColoredLabelled B)
    (A : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (U : OriginalLabelled B →ₗᵢ[ℂ] ColoredLabelled B),
    ColorMapFormula B V ∧ ColorMultiplierFormula B A ∧ A.IsSymmetric ∧
      NormalizedColorFormula B U ∧ V = (multiplier A 1).comp U.toContinuousLinearMap

def colorGap (m δ : ℝ) (n : ℕ) : ℝ := (m + n) / δ
def colorCoefficient (l m : ℝ) (n : ℕ) : ℝ := l * Real.exp (m + n)

def ColorCoefficientCancellationStatement : Prop :=
  ∀ l m δ : ℝ, 0 < δ → ∀ n : ℕ,
    colorCoefficient l m n * Real.exp (-δ * colorGap m δ n) = l

def permutationAverage (f : Configuration X N → ℂ) (x : Configuration X N) : ℂ :=
  ((N.factorial : ℝ) : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin N), f (fun i => x (π i))

def coloredPermutationAverage (f : Assignment N C → Configuration X N → ℂ)
    (σ : Assignment N C) (x : Configuration X N) : ℂ :=
  ((N.factorial : ℝ) : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    f (fun i => σ (π i)) (fun i => x (π i))

def PermutationInvariantLaw (B : ColorGeometry X N C) : Prop :=
  ∀ π : Equiv.Perm (Fin N), MeasurePreserving (fun x : Configuration X N =>
    fun i => x (π i)) B.law B.law

def ColorSymmetrizerStatement (B : ColorGeometry X N C) : Prop :=
  ColorBounds B → PermutationInvariantLaw B →
    ∃ (P : OriginalLabelled B →L[ℂ] OriginalLabelled B)
      (Q : ColoredLabelled B →L[ℂ] ColoredLabelled B),
      P.IsSymmetric ∧ Q.IsSymmetric ∧ P * P = P ∧ Q * Q = Q ∧
      (∀ f, ∀ᵐ x ∂B.law.restrict (originalAllowed B), P f x = permutationAverage f x) ∧
      (∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
        (Q f σ) x = coloredPermutationAverage (fun τ y => (f τ) y) σ x)

def ColorPermutationIntertwiningStatement (B : ColorGeometry X N C)
    (P : OriginalLabelled B →L[ℂ] OriginalLabelled B)
    (Q : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) : Prop :=
  ColorBounds B → PermutationInvariantLaw B → ColorMapFormula B V →
    (∀ f, ∀ᵐ x ∂B.law.restrict (originalAllowed B), P f x = permutationAverage f x) →
    (∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      (Q f σ) x = coloredPermutationAverage (fun τ y => (f τ) y) σ x) → Q.comp V = V.comp P

def NormalizedColorPermutationStatement (B : ColorGeometry X N C)
    (P : OriginalLabelled B →L[ℂ] OriginalLabelled B)
    (Q : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (U : OriginalLabelled B →ₗᵢ[ℂ] ColoredLabelled B) : Prop :=
  ColorBounds B → PermutationInvariantLaw B → NormalizedColorFormula B U →
    (∀ f, ∀ᵐ x ∂B.law.restrict (originalAllowed B), P f x = permutationAverage f x) →
    (∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      (Q f σ) x = coloredPermutationAverage (fun τ y => (f τ) y) σ x) →
    Q.comp U.toContinuousLinearMap = U.toContinuousLinearMap.comp P

def ColorMultiplierCommutationStatement (B : ColorGeometry X N C)
    (Q A : ColoredLabelled B →L[ℂ] ColoredLabelled B) : Prop :=
  ColorBounds B → PermutationInvariantLaw B → ColorMultiplierFormula B A →
    (∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      (Q f σ) x = coloredPermutationAverage (fun τ y => (f τ) y) σ x) → Q * A = A * Q

theorem scalarColorNormalization (B : ColorGeometry X N C) :
    ScalarColorNormalizationStatement B := by
  intro hw x
  have hs : 0 ≤ ∑ n, B.weight n * B.cutoff n x ^ 2 :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (hw n) (sq_nonneg _))
  have hp : 0 < colorWeight B x := by dsimp [colorWeight]; linarith
  refine ⟨hp, mul_nonneg (by norm_num) (Real.log_nonneg (by dsimp [colorWeight]; linarith)), ?_⟩
  have he : 2 * colorLog B x = Real.log (colorWeight B x) := by dsimp [colorLog]; ring
  rw [he, Real.exp_log hp]

theorem colorCoefficientCancellation : ColorCoefficientCancellationStatement := by
  intro l m δ hδ n
  have he : -δ * colorGap m δ n = -(m + n) := by
    dsimp [colorGap]
    field_simp
  rw [colorCoefficient, he, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem finiteColorConstruction (B : ColorGeometry X N C)
    (hmap : LabelledColorMapStatement B) (hnorm : ColorNormalizationOperatorStatement B)
    (hexp : ExponentialColorMultiplierStatement B) (hsquared : SquaredColorNormStatement B)
    (hisometry : NormalizedColorIsometryStatement B) : FiniteColorConstructionStatement B := by
  intro hB
  obtain ⟨V, hV⟩ := hmap hB
  obtain ⟨A, hA, hAf⟩ := hnorm hB
  obtain ⟨U, hU, heq⟩ := hisometry hsquared hB V A hV (hexp hB A hAf)
  exact ⟨V, A, U, hV, hAf, hA, hU, heq⟩

end SFLean.Full.Thermal.Sandwich
