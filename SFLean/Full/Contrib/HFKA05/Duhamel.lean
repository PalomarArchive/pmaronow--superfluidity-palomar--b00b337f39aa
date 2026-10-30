module

public import SFLean.W.HFKA05.Duhamel
public import SFLean.W.HFKA05.Forms

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.HFKA05

open BHYP

/-- Identification of the first ordered insertion with the actual bridge kernel.
Time is normalized to the fixed probability law already used by the path weight. -/
def EuclideanDuhamelStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ G : Set (Euclidean ι), IsOpen G →
    ∀ (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ), 0 ≤ M →
    ∀ hbound : ∀ x, |V x| ≤ M,
    ∀ P₀ P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G),
    KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G (fun _ => 0)) P₀ → HeatEvolutionStatement P₀ 0 →
    KernelPairingStatement (euclideanLaw ι) (euclideanFormDomain ι G)
      (euclideanKernel ι κ G V) P → HeatEvolutionStatement P M →
    let B := W.HFKA05.compressedPotential (euclideanLaw ι) V hV M hbound
      (euclideanFormDomain ι G)
    ∀ (g : Operators.physicalSpace (euclideanFormDomain ι G)) (t : ℝ), 0 < t →
      Integrable (W.HFKA05.duhamelAverage P₀ P B g t) Fix2.OP.timeLaw ∧
      P₀ t g - P t g = (t : ℂ) •
        ∫ s, W.HFKA05.duhamelAverage P₀ P B g t s ∂Fix2.OP.timeLaw

end SFLean.Full.Contrib.HFKA05
