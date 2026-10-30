module

public import SFLean.W.FKW2.Increment
public import SFLean.W.FKW2.Density

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators

namespace SFLean.Full.W.FKW2

open SFLean.Full.W.CC01.CFK SFLean.Full.Contrib.FKP

theorem ContainerFreeIncrementComparisonStatement_holds :
    SFLean.Full.Contrib.FKP.ContainerFreeIncrementComparisonStatement := by
  intro N U a hU hb t ht g
  have h := freeIncrementEnergy_le_path_deficit N U a t hU (g : ContainerL2 N)
  rw [path_pairing N U a hU hb t ht g] at h
  exact h

end SFLean.Full.W.FKW2
