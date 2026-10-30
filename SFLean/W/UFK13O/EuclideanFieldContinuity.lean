module

public import SFLean.W.UFK13O.CompComposition
public import SFLean.W.UFK13S.ContinuityAtZero
public import SFLean.W.UFK19.PeriodicFieldContinuity

@[expose] public section

/-! The Euclidean field continuity leaf. The semigroup law comes from the proved bridge
splitting and kernel-action carrier argument (copied from UFK12O into `UFK13O.Comp`); strong
continuity at zero and the growth bound come from the proved comparison with the supplied
zero-energy realization (UFK13S); the generic clamped-semigroup argument (UFK19) concludes. -/

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.UFK13O

theorem EuclideanFieldContinuityStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanFieldContinuityStatement := by
  intro ι _ _ κ hκ G hG hzero V hV M hM hbound P hpair hnegative g
  have hest := SFLean.Full.W.UFK13S.euclideanField_estimates ι κ hκ G hG hzero V hV M hM
    hbound P hpair hnegative
  have hadd := Comp.EuclideanFieldCompositionStatement_holds ι κ hκ G hG hzero V hV M hM
    hbound P hpair hnegative
  exact SFLean.Full.W.UFK19.clampedSemigroupContinuous P M hM (hnegative 0 le_rfl) hadd
    hest.1 hest.2 g

end SFLean.Full.W.UFK13O
