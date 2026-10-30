module

public import SFLean.Full.Contrib.UFK.PeriodicZeroLeaves

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Contrib.UFK09
open SFLean.Full.Contrib.BHYP

def PeriodicZeroKernelHermitianStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : ℝ) (ht : 0 < t) (x y : Periodic ι L),
      periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ x y =
        star (periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩ y x)

end SFLean.Full.Contrib.UFK09
