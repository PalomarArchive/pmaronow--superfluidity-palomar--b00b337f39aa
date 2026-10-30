module

public import SFLean.Full.Contrib.UFK.PeriodicFieldLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK22S

open BHYP

/-- Ambient kernel integration preserves the closed scalar carrier. -/
def KernelRangeStatement {X ι : Type} [MeasurableSpace X]
    (μ : Measure X) (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))
    (K : X → X → ℂ) : Prop :=
  ∀ f : Operators.physicalSpace D, ∃ u : Operators.physicalSpace D,
    (u : Lp ℂ 2 μ) =ᵐ[μ] fun x => ∫ y, K x y * (f : Lp ℂ 2 μ) y ∂μ

/-- Range membership for the periodic kernel and its conjugate transpose.
There is no evolution operator or insertion identity in this proposition. -/
def PeriodicKernelRangeStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration),
    let μ := periodicLaw ι L
    let D := periodicFormDomain ι L G
    let K := periodicKernel ι L κ G V t
    KernelRangeStatement μ D K ∧
      KernelRangeStatement μ D (fun x y => star (K y x))

end SFLean.Full.Contrib.UFK22S
