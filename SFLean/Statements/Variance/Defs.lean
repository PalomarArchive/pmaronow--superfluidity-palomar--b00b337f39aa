module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

/-!
# Chapter 5 vocabulary
Source: `04-variance.tex:7–19`, Definition 5.1 (`def:var-completion`).
Layer: Statements. Probability and continuity properties are separate hypotheses.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance
variable {X G : Type} [MeasurableSpace X] [MeasurableSpace G]

/-- Definition 5.1 (`def:var-completion`): every outgoing measure has mass at most one. -/
def IsSubProbKernel (q : Kernel X X) : Prop := ∀ x, q x Set.univ ≤ 1

/-- Definition 5.1 (`def:var-completion`): outgoing mass of the accepted kernel. -/
def outMass (q : Kernel X X) (x : X) : ℝ≥0∞ := q x Set.univ

/-- Definition 5.1 (`def:var-completion`): complete rejected moves by a point mass. -/
def completion (q : Kernel X X) : Kernel X X where
  toFun x := q x + (1 - q x Set.univ) • Measure.dirac x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (q.measurable_coe hs).add
      ((measurable_const.sub (q.measurable_coe MeasurableSet.univ)).mul
        ((Measure.measurable_coe hs).comp Measure.measurable_dirac))

/-- Definition 5.1 (`def:var-completion`): incoming density, used under absolute continuity. -/
def inDensity (q : Kernel X X) (μ : Measure X) : X → ℝ≥0∞ := (q ∘ₘ μ).rnDeriv μ

open Classical in
/-- Section 5.1 (`sec:var-hcr`): chi-square divergence, infinite without absolute continuity.
Reading: finite probability laws make their densities finite almost everywhere. -/
def chiSq (ν μ : Measure X) : ℝ≥0∞ :=
  if ν ≪ μ then ∫⁻ x, ENNReal.ofReal (((ν.rnDeriv μ x).toReal - 1) ^ 2) ∂μ else ∞

/-- Lemma 5.3 (`lem:var-mixture`): average out the independent parameter.
Reading: joint measurability is carried by the kernel on the product domain. -/
def mixture (p : Measure G) (Q : Kernel (G × X) X) : Kernel X X :=
  Q ∘ₖ (Kernel.const X p ×ₖ Kernel.id)

/-- Lemma 5.2 (`eq:var-gain`): difference of means under the two named laws.
Used only with integrability hypotheses or conclusions. -/
def meanGain (μ : Measure X) (Q : Kernel X X) (O : X → ℝ) : ℝ :=
  (∫ x, O x ∂(Q ∘ₘ μ)) - ∫ x, O x ∂μ

/-- Definition 5.1 (`def:var-completion`): the completed kernel is a probability kernel. -/
def DefVarCompletionStatement : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (q : Kernel X X),
    IsSubProbKernel q → IsMarkovKernel (completion q)

end SFLean.Variance
