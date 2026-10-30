module

public import SFLean.W.HFKA06.PeriodicHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Topology

namespace SFLean.Full.Contrib.HFKA06

open BHYP

/-- Uniqueness of the derivatives in the closed smooth core on the whole torus. -/
def PeriodicCoreClosabilityStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length),
    Set.InjOn Operators.scalar (periodicFormDomain ι L Set.univ)

/-- The bridge kernel realizes the heat of the explicitly constructed shift-one resolvent. -/
def PeriodicHeatKernelIdentityStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)), IsOpen G →
    ∀ (t : ℝ) (ht : 0 < t) (f g : Operators.physicalSpace (periodicFormDomain ι L G)),
      inner ℂ g (W.HFKA06.formHeat ι L κ hκ G t f) =
        ∫ z, kernelPair (periodicLaw ι L)
          (periodicKernel ι L κ G (fun _ => 0) ⟨t, ht⟩) f g z
            ∂((periodicLaw ι L).prod (periodicLaw ι L))

end SFLean.Full.Contrib.HFKA06
