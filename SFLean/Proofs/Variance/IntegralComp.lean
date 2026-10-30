module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-!
# Bochner integration through a composed law

Source: Aronow–Lopatto, commit `edaf382`, `sections/04-variance.tex`,
Lemma 5.2(2), equation `eq:var-gain`, proof at lines 47–53.
Target: L2, node N0d. Layer: Proofs.
Reading: prove exactly the frozen integration contract on general measurable spaces.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace SFLean.Variance

/-- N0d: integrability and the iterated Bochner integral for a composed law. -/
theorem node_integral_comp : NodeIntegralCompStatement := by
  intro X Y _ _ μ _ κ _ f hf
  have hfComp : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    simpa only [← Measure.comp_eq_comp_const_apply] using hf
  refine ⟨Measure.ae_integrable_of_integrable_comp hf, ?_, ?_⟩
  · simpa only [Kernel.const_apply] using hfComp.integral_comp
  · simpa only [← Measure.comp_eq_comp_const_apply, Kernel.const_apply] using
      Kernel.integral_comp hfComp

end SFLean.Variance
