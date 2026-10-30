module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The trace interfaces agree definitionally with ARCH-ENT's definitions. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def diagonal (b : HilbertBasis I ℂ H) (T : H →L[ℂ] H) (i : I) : ℝ :=
  (inner ℂ (b i) (T (b i))).re

def trace (b : HilbertBasis I ℂ H) (T : H →L[ℂ] H) : ℝ := ∑' i, diagonal b T i

def FinitePowerTrace (b : HilbertBasis I ℂ H) (T : H →L[ℂ] H) (q : ℝ) : Prop :=
  Summable (diagonal b (CFC.rpow T q))

def powerTrace (b : HilbertBasis I ℂ H) (T : H →L[ℂ] H) (q : ℝ) : ℝ :=
  trace b (CFC.rpow T q)

def Spectral (b : HilbertBasis I ℂ H) (T : H →L[ℂ] H) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i, T (b i) = (x i : ℂ) • b i

def ConjugateExponents (p q : ℝ) : Prop := 1 < p ∧ 1 < q ∧ 1 / p + 1 / q = 1

def ScalarSequenceHolderStatement (I : Type*) : Prop :=
  ∀ (u v : I → ℝ) (p q : ℝ), ConjugateExponents p q →
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
    Summable (fun i => (u i) ^ p) → Summable (fun i => (v i) ^ q) →
    Summable (fun i => u i * v i) ∧
      (∑' i, u i * v i) ≤ (∑' i, (u i) ^ p) ^ (1 / p) *
        (∑' i, (v i) ^ q) ^ (1 / q)

def PowerTraceSpectrumStatement (a : HilbertBasis I ℂ H) : Prop :=
  ∀ (T : H →L[ℂ] H) (p : ℝ), T.IsPositive → 0 < p → FinitePowerTrace a T p →
    ∃ (b : HilbertBasis I ℂ H) (v : I → ℝ), Spectral b T v ∧
      HasSum (fun i => (v i) ^ p) (powerTrace a T p)

def DiagonalPowerTraceStatement (a : HilbertBasis I ℂ H) : Prop :=
  ∀ (T : H →L[ℂ] H) (q : ℝ), T.IsPositive → 1 < q → FinitePowerTrace a T q →
    ∀ b : HilbertBasis I ℂ H,
      Summable (fun i => (diagonal b T i) ^ q) ∧
        (∑' i, (diagonal b T i) ^ q) ≤ powerTrace a T q

def PositiveProductTraceStatement (a : HilbertBasis I ℂ H) : Prop :=
  ∀ (A B : H →L[ℂ] H) (p q : ℝ), ConjugateExponents p q →
    A.IsPositive → B.IsPositive → FinitePowerTrace a A p → FinitePowerTrace a B q →
    ∀ (b : HilbertBasis I ℂ H) (u : I → ℝ), Spectral b A u →
    Summable (fun i => u i * diagonal b B i) →
    Summable (diagonal a (A * B)) ∧ trace a (A * B) = ∑' i, u i * diagonal b B i

def PositiveTraceHolderStatement (a : HilbertBasis I ℂ H) : Prop :=
  ∀ (A B : H →L[ℂ] H) (p q : ℝ), ConjugateExponents p q →
    A.IsPositive → B.IsPositive → FinitePowerTrace a A p → FinitePowerTrace a B q →
    Summable (diagonal a (A * B)) ∧ trace a (A * B) ≤
      (powerTrace a A p) ^ (1 / p) * (powerTrace a B q) ^ (1 / q)

def SlabExponentsStatement : Prop :=
  ∀ β δ : ℝ, 0 < δ → δ < β → ConjugateExponents (β / (β - δ)) (β / δ)

theorem scalarSequenceHolder : ScalarSequenceHolderStatement I := by
  intro u v p q hpq hu hv hup hvq
  have hc : p.HolderConjugate q :=
    { inv_add_inv_eq_inv := by simpa only [one_div, inv_one] using hpq.2.2
      left_pos := lt_trans zero_lt_one hpq.1
      right_pos := lt_trans zero_lt_one hpq.2.1 }
  exact Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hc hu hv hup hvq

theorem slabExponents : SlabExponentsStatement := by
  intro β δ hδ hδβ
  have hβ : 0 < β := lt_trans hδ hδβ
  have hd : 0 < β - δ := sub_pos.mpr hδβ
  refine ⟨(one_lt_div hd).2 (by linarith), (one_lt_div hδ).2 hδβ, ?_⟩
  field_simp
  ring

theorem positiveTraceHolder (a : HilbertBasis I ℂ H)
    (hspectrum : PowerTraceSpectrumStatement a) (hdiagonal : DiagonalPowerTraceStatement a)
    (hproduct : PositiveProductTraceStatement a) : PositiveTraceHolderStatement a := by
  intro A B p q hpq hA hB hAp hBq
  obtain ⟨b, u, hu, hup⟩ := hspectrum A p hA (lt_trans zero_lt_one hpq.1) hAp
  obtain ⟨hvq, hvle⟩ := hdiagonal B q hB hpq.2.1 hBq b
  obtain ⟨huv, hbound⟩ := scalarSequenceHolder u (diagonal b B) p q hpq hu.1
    (fun i => hB.re_inner_nonneg_right _) hup.summable hvq
  obtain ⟨hprod, htrace⟩ := hproduct A B p q hpq hA hB hAp hBq b u hu huv
  refine ⟨hprod, ?_⟩
  rw [htrace]
  apply hbound.trans
  rw [hup.tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by
    rw [← hup.tsum_eq]
    exact tsum_nonneg (fun i => Real.rpow_nonneg (hu.1 i) p)) _)
  exact Real.rpow_le_rpow
    (tsum_nonneg (fun i => Real.rpow_nonneg (hB.re_inner_nonneg_right _) q)) hvle
    (one_div_nonneg.mpr (lt_trans zero_lt_one hpq.2.1).le)

end SFLean.Full.Thermal.Sandwich
