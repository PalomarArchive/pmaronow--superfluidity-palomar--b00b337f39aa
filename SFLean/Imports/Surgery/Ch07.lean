module

public import SFLean.Statements.Surgery.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# The single envelope input used from (H5)(d)
Source: `06-surgery.tex`, Definition 7.2(d), lines 101–105; Lemma 7.13(4), lines 501–505.
The construction and averaging of the random environment belong to L1.
This import is a hypothesis about its actual probability law and exponential statistic.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SFLean.Surgery

/-- Definition 7.2 (`def:surgery-hypotheses`), (H5)(d), one instantiated endpoint bound.
Reading: b is C_fin(c_×)/K; no environmental law is constructed in L3. -/
def H5dInstanceStatement {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (θx b : ℝ) : Prop :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (θx * X x)) ∂μ ≤ ENNReal.ofReal (1 + b)

end SFLean.Surgery
