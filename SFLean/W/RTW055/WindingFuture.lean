module

public import SFLean.W.RTW055.Bounds
public import SFLean.W.RTW055.FutureSum
public import SFLean.W.RTW055.Measurability

@[expose] public section

noncomputable section
open MeasureTheory

namespace SFLean.Full.W.RTW055
open SFLean.Full.Routes

theorem WindingFutureAssemblyStatement_holds :
    SFLean.Full.Routes.WindingFutureAssemblyStatement := by
  intro hpoint _hsum hstep R Rc hRc
  obtain ⟨C, hC, hconditional⟩ := hstep R Rc hRc
  refine ⟨C*decaySum, mul_nonneg hC decaySum_nonneg, ?_⟩
  intro K hK
  have : IsProbabilityMeasure (windingLaw K) := windingLaw_probability K hK
  apply testFuture_of_decay _ _ C hC
  · intro u v huv _
    exact winding_past_mono K R Rc huv
  · intro u _
    exact winding_past_le K R Rc u
  · intro u _
    exact ⟨(measurable_winding_tests K R Rc u).1,
      fun z => (winding_tests_bounds hpoint R Rc K hRc hK u z).1⟩
  · intro u _
    exact ⟨(measurable_winding_tests K R Rc u).2,
      fun z => (winding_tests_bounds hpoint R Rc K hRc hK u z).2⟩
  · exact hconditional K hK

end SFLean.Full.W.RTW055
