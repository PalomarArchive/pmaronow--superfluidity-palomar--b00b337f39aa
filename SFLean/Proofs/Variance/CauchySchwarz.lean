module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Squared integral Cauchy–Schwarz

Source: Aronow–Lopatto, commit `edaf382`, `sections/04-variance.tex`,
Lemma 5.2 (`lem:var-hcr`), proof of part (2).
Target: L2, node N1. The measure and functions have exactly the frozen contract's hypotheses.
-/

noncomputable section

open MeasureTheory

namespace SFLean.Variance

/-- The integral of a product agrees with the inner product of its L² classes. -/
lemma integral_mul_eq_inner_toLp {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp [hfx, hgx, mul_comm]

/-- N1, Lemma 5.2 (`lem:var-hcr`): integrability and squared Cauchy–Schwarz. -/
theorem node_cauchy_schwarz : NodeCauchySchwarzStatement := by
  intro X _ μ f g hf hg
  refine ⟨hf.integrable_mul hg, hf.integrable_sq, hg.integrable_sq, ?_⟩
  have hcs := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  rw [← integral_mul_eq_inner_toLp hf hg, ← integral_mul_eq_inner_toLp hf hf,
    ← integral_mul_eq_inner_toLp hg hg] at hcs
  simpa only [pow_two] using hcs

end SFLean.Variance
