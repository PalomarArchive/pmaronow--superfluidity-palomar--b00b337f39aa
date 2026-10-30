module

public import SFLean.Full.Thermal.Sandwich.Colors
public import SFLean.Full.Thermal.Sandwich.OperatorAdapters
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

/-! Labelled kernel comparison precedes the symmetric trace. All laws are explicit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace SFLean.Full.Thermal.Sandwich

variable {Y : Type*} [MeasurableSpace Y]

def LabelledDominationStatement (μ : Measure Y) (tested colored : Y → Y → ℝ) : Prop :=
  ∀ᵐ yz ∂μ.prod μ, tested yz.1 yz.2 ≤ colored yz.1 yz.2

def OuterKernelNonnegativeStatement (μ : Measure Y) (outer : Y → Y → ℝ) : Prop :=
  ∀ᵐ yz ∂μ.prod μ, 0 ≤ outer yz.2 yz.1

def KernelMomentIdentityStatement (μ : Measure Y) (outer tested : Y → Y → ℝ)
    (M Z : ℝ) : Prop :=
  Integrable (fun yz : Y × Y => outer yz.2 yz.1 * tested yz.1 yz.2) (μ.prod μ) ∧
    M = (∫ yz : Y × Y, outer yz.2 yz.1 * tested yz.1 yz.2 ∂μ.prod μ) / Z

def KernelTraceIdentityStatement (μ : Measure Y) (outer colored : Y → Y → ℝ)
    (R : ℝ) : Prop :=
  Integrable (fun yz : Y × Y => outer yz.2 yz.1 * colored yz.1 yz.2) (μ.prod μ) ∧
    R = ∫ yz : Y × Y, outer yz.2 yz.1 * colored yz.1 yz.2 ∂μ.prod μ

def KernelProductTraceStatement (μ : Measure Y) : Prop :=
  SFinite μ → ∀ (I : Type*) [Countable I],
    ∀ (a : HilbertBasis I ℂ (Lp ℂ 2 μ)) (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (kA kB : Y → Y → ℂ),
    MemLp (fun yz : Y × Y => kA yz.1 yz.2) 2 (μ.prod μ) →
    MemLp (fun yz : Y × Y => kB yz.1 yz.2) 2 (μ.prod μ) →
    (∀ f, ∀ᵐ x ∂μ, Integrable (fun y => kA x y * f y) μ ∧
      A f x = ∫ y, kA x y * f y ∂μ) →
    (∀ f, ∀ᵐ x ∂μ, Integrable (fun y => kB x y * f y) μ ∧
      B f x = ∫ y, kB x y * f y ∂μ) →
    Integrable (fun yz : Y × Y => kA yz.2 yz.1 * kB yz.1 yz.2) (μ.prod μ) ∧
      Summable (diagonal a (A * B)) ∧
      trace a (A * B) = (∫ yz : Y × Y, kA yz.2 yz.1 * kB yz.1 yz.2 ∂μ.prod μ).re

def RealKernelRepresents (μ : Measure Y) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (k : Y → Y → ℝ) : Prop :=
  MemLp (fun yz : Y × Y => (k yz.1 yz.2 : ℂ)) 2 (μ.prod μ) ∧
    ∀ f, ∀ᵐ x ∂μ, Integrable (fun y => (k x y : ℂ) * f y) μ ∧
      T f x = ∫ y, (k x y : ℂ) * f y ∂μ

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

def expandedColorKernel (B : ColorGeometry X N C)
    (k : Assignment N C → Configuration X N → Configuration X N → ℝ)
    (x y : Configuration X N) : ℝ := by
  classical
  exact ∑ σ : Assignment N C,
    if x ∈ colorAllowed B σ ∧ y ∈ colorAllowed B σ then
      colorAmplitude B σ x * colorAmplitude B σ y * k σ x y else 0

def PositiveCutoffs (B : ColorGeometry X N C) : Prop :=
  ∀ n x, B.cutoff n x ∈ Icc 0 1

def SectorHeatKernelStatement (B : ColorGeometry X N C) {J : Assignment N C → Type*}
    (K : ∀ σ, Hamiltonian (Lp ℂ 2 (B.law.restrict (colorAllowed B σ))) (J σ))
    (δ : ℝ) (k : Assignment N C → Configuration X N → Configuration X N → ℝ) : Prop :=
  ∀ σ, RealKernelRepresents (B.law.restrict (colorAllowed B σ)) (heat (K σ) δ) (k σ)

def ColorKernelExpansionStatement (B : ColorGeometry X N C) {J : Assignment N C → Type*}
    (L : Hamiltonian (ColoredLabelled B) (Σ σ, J σ))
    (K : ∀ σ, Hamiltonian (Lp ℂ 2 (B.law.restrict (colorAllowed B σ))) (J σ))
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) (δ : ℝ)
    (k : Assignment N C → Configuration X N → Configuration X N → ℝ) : Prop :=
  SFinite B.law → ColorBounds B → ColorMapFormula B V → 0 < δ →
    SectorFormRealization B L K → HeatRegular L → (∀ σ, HeatRegular (K σ)) →
    DirectSumHeatStatement B L K → SectorHeatKernelStatement B K δ k →
      RealKernelRepresents (B.law.restrict (originalAllowed B))
        (V.adjoint.comp ((heat L δ).comp V)) (expandedColorKernel B k)

/-- Input supplied by the marked-path kernel package, on labelled configurations. -/
def MarkedColorDominationStatement (B : ColorGeometry X N C)
    (tested : Configuration X N → Configuration X N → ℝ)
    (k : Assignment N C → Configuration X N → Configuration X N → ℝ) : Prop :=
  LabelledDominationStatement (B.law.restrict (originalAllowed B)) tested (expandedColorKernel B k)

def SymmetricTraceRestrictionStatement
    {H F I J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ F) : Prop :=
  ∀ (i : H →ₗᵢ[ℂ] F) (A T : F →L[ℂ] F) (B S : H →L[ℂ] H) (p q : ℝ),
    ConjugateExponents p q → A.IsPositive → T.IsPositive →
    FinitePowerTrace b A p → FinitePowerTrace b T q →
    i.toContinuousLinearMap.comp B = A.comp i.toContinuousLinearMap →
    i.toContinuousLinearMap.comp S = T.comp i.toContinuousLinearMap →
    A.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).comp A →
    T.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).comp T →
    Summable (diagonal a (B * S)) ∧ Summable (diagonal b (A * (i.toContinuousLinearMap.comp
      i.toContinuousLinearMap.adjoint) * T)) ∧
      trace b (A * (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) * T) =
        trace a (B * S)

theorem momentTraceDomination (μ : Measure Y) (outer tested colored : Y → Y → ℝ)
    (M Z R : ℝ) (hZ : 0 < Z)
    (houter : ∀ᵐ yz ∂μ.prod μ, 0 ≤ outer yz.2 yz.1)
    (hbound : LabelledDominationStatement μ tested colored)
    (hmoment : KernelMomentIdentityStatement μ outer tested M Z)
    (htrace : KernelTraceIdentityStatement μ outer colored R) : M ≤ R / Z := by
  rw [hmoment.2, htrace.2]
  apply div_le_div_of_nonneg_right _ hZ.le
  apply integral_mono_ae hmoment.1 htrace.1
  filter_upwards [houter, hbound] with yz ho hb
  exact mul_le_mul_of_nonneg_left hb ho

end SFLean.Full.Thermal.Sandwich
