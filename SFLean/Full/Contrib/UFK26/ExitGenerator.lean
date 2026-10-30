module

public import SFLean.Full.Contrib.UFK.ZeroIdentification

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.UFK26
open Contrib.BHYP Contrib.UFK

def euclideanExitKernelCorrection {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Set (Euclidean ι)) (v u : W.HFKA02.formSubmodule G) (n : ℕ) : ℂ :=
  ((Contrib.HFKA.bufferTime n)⁻¹ : ℂ) * star (
    (∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) Set.univ (fun _ => 0)
        ⟨Contrib.HFKA.bufferTime n, W.HFKA.bufferTime_pos n⟩)
      (Operators.scalar (v : W.HFKA02.Jet ι))
      (Operators.scalar (u : W.HFKA02.Jet ι)) z
      ∂((euclideanLaw ι).prod (euclideanLaw ι))) -
    (∫ z, kernelPair (euclideanLaw ι)
      (euclideanKernel ι (fun _ => 1) G (fun _ => 0)
        ⟨Contrib.HFKA.bufferTime n, W.HFKA.bufferTime_pos n⟩)
      (Operators.scalar (v : W.HFKA02.Jet ι))
      (Operators.scalar (u : W.HFKA02.Jet ι)) z
      ∂((euclideanLaw ι).prod (euclideanLaw ι))))

/-- A quantitative kernel estimate for paths that leave the open set.  Its
constants may depend on the compactly supported core vector, but not on the
form-domain test vector or on time. -/
def EuclideanExitKernelGaussianBoundStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)),
    IsOpen G →
    ∀ v : W.HFKA02.formSubmodule G, (v : W.HFKA02.Jet ι) ∈ euclideanSmoothJets ι G →
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ u : W.HFKA02.formSubmodule G, ∀ n,
        ‖euclideanExitKernelCorrection G v u n‖ ≤
          C * Real.exp (-c / Contrib.HFKA.bufferTime n) * ‖u‖

end SFLean.Full.Contrib.UFK26
