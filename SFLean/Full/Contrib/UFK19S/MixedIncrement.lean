module

public import SFLean.Full.Contrib.UFK.PeriodicFieldLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.UFK19S

open BHYP HFKA05

/-- The terminal interval carries zero potential in the second pairing. -/
def PeriodicMixedIncrementStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (_hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (_hG : IsOpen G)
    (_hzero : HFKA.periodicZeroEnergy ι L κ G)
    (V : Periodic ι L → ℝ) (_hV : Measurable V) (M : ℝ) (_hM : 0 ≤ M)
    (_hbound : ∀ x, |V x| ≤ M)
    (Q : ℝ → Operators.physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      Operators.physicalSpace (periodicFormDomain ι L G)),
    KernelPairingStatement (periodicLaw ι L) (periodicFormDomain ι L G)
      (periodicKernel ι L κ G (fun _ => 0)) Q →
    ∀ (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
      (f g : Operators.physicalSpace (periodicFormDomain ι L G)),
      Integrable (kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ G V ⟨s+t, add_pos hs ht⟩) f g)
          ((periodicLaw ι L).prod (periodicLaw ι L)) →
      Integrable (kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ G V ⟨s, hs⟩) (Q t f) g)
          ((periodicLaw ι L).prod (periodicLaw ι L)) →
      ‖(∫ z, kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G V ⟨s+t, add_pos hs ht⟩) f g z
            ∂((periodicLaw ι L).prod (periodicLaw ι L))) -
        (∫ z, kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G V ⟨s, hs⟩) (Q t f) g z
            ∂((periodicLaw ι L).prod (periodicLaw ι L)))‖ ≤
        Real.exp (M*s) * (Real.exp (M*t)-1) * ‖f‖ * ‖g‖

end SFLean.Full.Contrib.UFK19S
