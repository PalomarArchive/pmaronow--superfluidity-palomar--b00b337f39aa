module

public import SFLean.Full.Contrib.HFKA02.Nodes

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace SFLean.Full.Contrib.UFK24

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.HFKA02
open SFLean.Full.Operators SFLean.Full.W.HFKA02

/-- Pointwise strong convergence of the projected heat evolutions on the fixed inner exhaustion.
This is the time-level statement from which the corresponding Laplace convergence follows by
the integrable exponential bound. -/
def ProjectedHeatStrongConvergenceStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)),
    IsOpen G → Bornology.IsBounded G →
    ∀ (P : ℝ → Space ι G →L[ℂ] Space ι G), KernelSemigroup ι G P →
    ∀ (Pₙ : ∀ n, ℝ → Space ι (innerDomain G n) →L[ℂ] Space ι (innerDomain G n)),
    (∀ n, KernelSemigroup ι (innerDomain G n) (Pₙ n)) → ∀ f : Space ι G,
    ∀ t : ℝ, 0 < t →
      Tendsto (fun n =>
        ((Pₙ n t (projectInput (innerDomain G n) (f : EuclideanL2 ι)) :
          Space ι (innerDomain G n)) : EuclideanL2 ι)) atTop
        (𝓝 ((P t f : Space ι G) : EuclideanL2 ι))

end SFLean.Full.Contrib.UFK24
