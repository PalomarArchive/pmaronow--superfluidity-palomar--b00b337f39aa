module

public import SFLean.W.CFIX.Dictionaries
public import SFLean.W.CCAL.Permutation

@[expose] public section

noncomputable section
namespace SFLean.Full.W.CFIX
open SFLean.Full.Contrib

theorem PositivePermutationStatementV3_holds : CFIX.PositivePermutationStatementV3 := by
  intro hkernel hsym hdist hjet hfk q hq hp
  obtain ⟨h, hr, _⟩ := hkernel hjet hfk (SUPC.region q)
    (SFLean.Full.W.CCAL.energy_geometry_valid q hq)
  exact SFLean.Full.W.CCAL.positivePermutation_of_traces (CCAL.energyParameters q) h
    (hsym (CCAL.energyParameters q) h hp hr) (hdist (CCAL.energyParameters q) h hp hr) hp

end SFLean.Full.W.CFIX
