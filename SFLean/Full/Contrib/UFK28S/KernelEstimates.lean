module

public import SFLean.W.UFK28S.PeriodicLaplacian
public import SFLean.W.HFKA06.KernelIntegrability
public import SFLean.W.HFKA.Geometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.Contrib.UFK28S

open Operators BHYP HFKA W.UFK28S

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

def freeCoefficient (κ : ι → ℝ) (f g : PeriodicL2 ι L) (n : ℕ) : ℂ :=
  ((bufferTime n)⁻¹ : ℂ) *
    (inner ℂ f g - star (∫ z, kernelPair (periodicLaw ι L)
      (periodicKernel ι L κ univ (fun _ => 0)
        ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩) f g z
          ∂((periodicLaw ι L).prod (periodicLaw ι L))))

def exitPair (κ : ι → ℝ) (G : Set (Periodic ι L))
    (f g : PeriodicL2 ι L) (n : ℕ) : ℂ :=
  ∫ z, kernelPair (periodicLaw ι L)
    (fun x y => periodicKernel ι L κ univ (fun _ => 0)
        ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩ x y -
      periodicKernel ι L κ G (fun _ => 0)
        ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩ x y) f g z
      ∂((periodicLaw ι L).prod (periodicLaw ι L))

/-- The free periodic Gaussian coefficient has its differential limit. -/
def PeriodicFreeCoefficientStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)
    (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ (f : Periodic ι L → ℂ)
      (hf : ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)))
      (hfm : MemLp f 2 (periodicLaw ι L)) (g : PeriodicL2 ι L),
      Tendsto (freeCoefficient ι L κ (hfm.toLp f) g) atTop
        (𝓝 (inner ℂ (laplacianLp ι L κ f hf) g))

/-- Compact interior support makes the unscaled exit pairing fourth order. -/
def PeriodicExitPairBoundStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)
    (κ : ι → ℝ), (∀ i, 0 < κ i) →
    ∀ (G : Set (Periodic ι L)), IsOpen G →
    ∀ (f : Periodic ι L → ℂ),
      ContDiff ℝ ∞ (fun z => f (periodicProject ι L z)) →
      HasCompactSupport f → tsupport f ⊆ G →
    ∀ hfm : MemLp f 2 (periodicLaw ι L),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : PeriodicL2 ι L) (n : ℕ),
        ‖exitPair ι L κ G (hfm.toLp f) g n‖ ≤
          C * (bufferTime n)^4 * ‖g‖

end SFLean.Full.Contrib.UFK28S
