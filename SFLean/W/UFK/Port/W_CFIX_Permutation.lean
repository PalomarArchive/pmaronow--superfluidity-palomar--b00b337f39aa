module

public import SFLean.W.CFIX.Permutation
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFIX_Model

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CFIX


open SFLean.Full.Contrib

theorem P_W_CFIX_PositivePermutationStatementV3_holds : SFLean.Full.Contrib.UFK.P_Contrib_CFIX_PositivePermutationStatementV3 := by
  intro hkernel hsym hdist hjet hfk q hq hp
  obtain ⟨h, hr, _⟩ := hkernel hjet hfk (_root_.SFLean.Full.Contrib.SUPC.region q)
    (_root_.SFLean.Full.W.CCAL.energy_geometry_valid q hq)
  exact _root_.SFLean.Full.W.CCAL.positivePermutation_of_traces (_root_.SFLean.Full.Contrib.CCAL.energyParameters q) h
    (hsym (_root_.SFLean.Full.Contrib.CCAL.energyParameters q) h hp hr) (hdist (_root_.SFLean.Full.Contrib.CCAL.energyParameters q) h hp hr) hp

end SFLean.Full.W.UFK
