module

-- Vendored from openai/math@1581d4cb OAI/Analysis/HardSphere/Kernels/KernelPi.lean, Apache-2.0; adapted for Lean v4.35.0-rc2 / Mathlib 0653561 (see docs/PORT_LOG-openai-math.md)
public import Mathlib
public import OAI.Analysis.HardSphere.Kernels.FiniteKernelPi

@[expose] public section

namespace OAI

section

section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace HardSphere.Comparison
variable {W I : Type*} [MeasurableSpace W] [Fintype I]
  {X : I→Type*} [∀i,MeasurableSpace (X i)]

lemma finiteKernelPi_finite (κ : ∀i,Kernel W (X i)) [∀i,IsFiniteKernel (κ i)] :
    IsFiniteKernel (finiteKernelPi κ) := inferInstance
instance finiteKernelPi_markov (κ : ∀i,Kernel W (X i)) [∀i,IsMarkovKernel (κ i)] :
    IsMarkovKernel (finiteKernelPi κ) := by
  constructor
  intro w
  rw [finiteKernelPi_apply]
  infer_instance

end HardSphere.Comparison

end
end

end

end OAI
