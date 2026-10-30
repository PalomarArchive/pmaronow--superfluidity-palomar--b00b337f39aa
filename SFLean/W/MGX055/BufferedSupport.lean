module

public import SFLean.Full.Magnetic.GraphNodes
public import OAI.Analysis.HardSphere.Comparison.LaplaceIntegrand

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX055

open SFLean.Full.Magnetic

/-- The Laplace vector is fixed by the transition at time zero. -/
theorem transition_zero_laplace (p : Problem) (hp : SemigroupPackage p) (f : Hilbert p) :
    transition p 0 (laplace p f) = laplace p f := by
  have hproject : shiftedTransition p 0 (laplace p f) = laplace p f :=
    OAI.HardSphere.semigroupLaplace_project (shiftedTransition p)
      hp.1 hp.2.1 hp.2.2.1 f
  simpa [shiftedTransition] using hproject

/-- Buffered Laplace vectors vanish outside the closure of the buffered domain. -/
theorem N13BufferedSupportStatement_holds : SFLean.Full.Magnetic.N13BufferedSupportStatement := by
  intro hsupport hconstruction hgeometry hsemigroup p hp n f
  have hv : Valid (bufferedProblem p n) := (hgeometry p hp.1).1 n |>.2.2
  have hfixed := transition_zero_laplace (bufferedProblem p n)
    (hsemigroup (bufferedProblem p n) hv) f
  have hs := hsupport hconstruction (bufferedProblem p n) hv 0 (le_refl 0)
    (laplace (bufferedProblem p n) f)
  rw [hfixed] at hs
  change ∀ᵐ X ∂Operators.torusLaw p.N p.M,
    X ∉ closure (buffered p n) → laplace (bufferedProblem p n) f X = 0
  filter_upwards [hs] with X hX
  intro hXclosure
  exact hX (fun hXbuffer => hXclosure (subset_closure hXbuffer))

end SFLean.Full.W.MGX055
