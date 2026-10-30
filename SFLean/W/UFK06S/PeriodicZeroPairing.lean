module

public import SFLean.Full.Contrib.UFK.PeriodicZeroLeaves
public import SFLean.W.UFK06S.BoundedKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK06S

open SFLean.Full.Contrib.BHYP

theorem PeriodicZeroPairingStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicZeroPairingStatement := by
  classical
  intro ι _ _ L κ hκ G hG
  let := HFKA06.periodicLaw_finite ι L
  let S := Operators.physicalSpace (periodicFormDomain ι L G)
  have hp : ∀ t : Defs.Paths.Duration, ∃ T : S →L[ℂ] S, ∀ f g : S,
      inner ℂ g (T f) = ∫ z, kernelPair (periodicLaw ι L)
        (periodicKernel ι L κ G (fun _ => 0) t) f g z
          ∂((periodicLaw ι L).prod (periodicLaw ι L)) := by
    intro t
    obtain ⟨C, hC, hb⟩ := HFKA06.periodicKernel_zero_uniform_bound ι L κ hκ t
    exact bounded_kernel_operator (periodicLaw ι L)
      (periodicKernel ι L κ G (fun _ => 0) t)
      (HFKA06.measurable_periodicKernel_zero ι L κ hκ G hG t) C hC (hb G hG) S
  choose T hT using hp
  refine ⟨fun t => if ht : 0 < t then T ⟨t, ht⟩ else 1, ?_, ?_⟩
  · intro t ht f g
    refine ⟨HFKA06.kernelPair_zero_integrable ι L κ hκ G hG ⟨t, ht⟩ f g, ?_⟩
    simpa only [dite_eq_left ht] using hT ⟨t, ht⟩ f g
  · intro t ht
    simp only [dite_eq_right (not_lt_of_ge ht)]

end SFLean.Full.W.UFK06S
