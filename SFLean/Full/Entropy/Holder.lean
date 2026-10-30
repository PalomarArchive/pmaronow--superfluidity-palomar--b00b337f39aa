module

public import SFLean.Full.Entropy.Definitions
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The conjugate exponents used at [BEC] slab:522–532. -/
def ConjugateExponents (p q : ℝ) : Prop := 1 < p ∧ 1 < q ∧ 1/p + 1/q = 1

def FinitePowerTrace (a : HilbertBasis ℕ ℂ E) (T : E →L[ℂ] E) (p : ℝ) : Prop :=
  Summable (diagonal a (CFC.rpow T p))

/-- Spectral decomposition and trace formula from a finite positive power trace. -/
def PowerTraceSpectrumStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (T : E →L[ℂ] E) (p : ℝ), T.IsPositive → 0 < p → FinitePowerTrace a T p →
    ∃ (b : HilbertBasis ℕ ℂ E) (v : ℕ → ℝ), Spectral b T v ∧
      HasSum (fun i => (v i)^p) (trace a (CFC.rpow T p))

/-- Jensen in an eigenbasis bounds the power of each diagonal entry. -/
def DiagonalPowerTraceStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (T : E →L[ℂ] E) (q : ℝ), T.IsPositive → 1 < q → FinitePowerTrace a T q →
    ∀ b : HilbertBasis ℕ ℂ E,
      Summable (fun i => (diagonal b T i)^q) ∧
        (∑' i, (diagonal b T i)^q) ≤ trace a (CFC.rpow T q)

/-- Scalar sequence Hölder; only nonnegative scalar sums occur. -/
def ScalarSequenceHolderStatement : Prop :=
  ∀ (u v : ℕ → ℝ) (p q : ℝ), ConjugateExponents p q →
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
    Summable (fun i => (u i)^p) → Summable (fun i => (v i)^q) →
    Summable (fun i => u i*v i) ∧
      (∑' i, u i*v i) ≤ (∑' i, (u i)^p)^(1/p) * (∑' i, (v i)^q)^(1/q)

/-- Cyclic trace expansion in the power-trace class used by positive Hölder. -/
def PositiveProductTraceStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (A B : E →L[ℂ] E) (p q : ℝ), ConjugateExponents p q →
    A.IsPositive → B.IsPositive → FinitePowerTrace a A p → FinitePowerTrace a B q →
    ∀ (b : HilbertBasis ℕ ℂ E) (u : ℕ → ℝ), Spectral b A u →
    Summable (fun i => u i * diagonal b B i) →
    Summable (diagonal a (A*B)) ∧ trace a (A*B) = ∑' i, u i * diagonal b B i

/-- [BEC] slab:522–532, positive trace Hölder on the infinite-dimensional space. -/
def PositiveTraceHolderStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (A B : E →L[ℂ] E) (p q : ℝ), ConjugateExponents p q →
    A.IsPositive → B.IsPositive → FinitePowerTrace a A p → FinitePowerTrace a B q →
    Summable (diagonal a (A*B)) ∧ trace a (A*B) ≤
      (trace a (CFC.rpow A p))^(1/p) * (trace a (CFC.rpow B q))^(1/q)

/-- Application exponents retain the strict time ordering explicitly. -/
def SlabExponentsStatement : Prop :=
  ∀ β δ : ℝ, 0 < δ → δ < β → ConjugateExponents (β/(β-δ)) (β/δ)

theorem scalar_sequence_holder : ScalarSequenceHolderStatement := by
  intro u v p q hpq hu hv hup hvq
  have hc : p.HolderConjugate q :=
    { inv_add_inv_eq_inv := by simpa only [one_div, inv_one] using hpq.2.2
      left_pos := lt_trans zero_lt_one hpq.1
      right_pos := lt_trans zero_lt_one hpq.2.1 }
  exact Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hc hu hv hup hvq

theorem slab_exponents : SlabExponentsStatement := by
  intro β δ hδ hδβ
  have hβ : 0 < β := lt_trans hδ hδβ
  have hd : 0 < β - δ := sub_pos.mpr hδβ
  refine ⟨(one_lt_div hd).2 (by linarith), (one_lt_div hδ).2 hδβ, ?_⟩
  field_simp
  ring

theorem positive_trace_holder (a : HilbertBasis ℕ ℂ E)
    (hspectrum : PowerTraceSpectrumStatement a) (hdiagonal : DiagonalPowerTraceStatement a)
    (hscalar : ScalarSequenceHolderStatement) (hproduct : PositiveProductTraceStatement a) :
    PositiveTraceHolderStatement a := by
  intro A B p q hpq hA hB hAp hBq
  obtain ⟨b,u,hu,hup⟩ := hspectrum A p hA (lt_trans zero_lt_one hpq.1) hAp
  obtain ⟨hvq,hvle⟩ := hdiagonal B q hB hpq.2.1 hBq b
  obtain ⟨huv,hbound⟩ := hscalar u (diagonal b B) p q hpq hu.1
    (fun i => hB.re_inner_nonneg_right _) hup.summable hvq
  obtain ⟨hprod,htrace⟩ := hproduct A B p q hpq hA hB hAp hBq b u hu huv
  refine ⟨hprod, ?_⟩
  rw [htrace]
  apply hbound.trans
  rw [hup.tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by
    rw [← hup.tsum_eq]
    exact tsum_nonneg (fun i => Real.rpow_nonneg (hu.1 i) p)) _)
  apply Real.rpow_le_rpow
  · exact tsum_nonneg (fun i => Real.rpow_nonneg (hB.re_inner_nonneg_right _) q)
  · exact hvle
  · exact one_div_nonneg.mpr (lt_trans zero_lt_one hpq.2.1).le

end
end SFLean.Full.Entropy
