module

public import SFLean.W.THW079.Product
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.Contrib.RESID4

/-- Absolute nuclear expansions give square integrable kernels on any named law. -/
def NuclearKernelStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (c : ℕ → ℂ) (u v : ℕ → Lp ℂ 2 μ),
    Summable (fun k => ‖c k‖ * ‖u k‖ * ‖v k‖) →
    MemLp (fun z : X × X => ∑' k, c k * u k z.1 * star (v k z.2)) 2 (μ.prod μ)

end SFLean.Full.Contrib.RESID4
