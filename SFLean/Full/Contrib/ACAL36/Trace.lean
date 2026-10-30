module

public import SFLean.Full.Contrib.ACAL.Quantum

@[expose] public section

noncomputable section

namespace SFLean.Full.Contrib.ACAL36
open SFLean.Full.Thermal.Energy

/-- The zero-field minmax heat sum at twice the physical temperature is finite. -/
def DoubledTemperatureTraceStatement : Prop :=
  ∀ p : Parameters, parametersValid p → nonzeroSector p.geometry (radius p) p.N →
    partition { p with T := 2 * p.T } p.N (fun _ => 0) ≠ ⊤

end SFLean.Full.Contrib.ACAL36
