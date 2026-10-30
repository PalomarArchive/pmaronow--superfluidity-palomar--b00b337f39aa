module

public import SFLean.Full.Contrib.CRM.Insertion
public import SFLean.W.DEDUP03.CutoffMass

@[expose] public section

namespace SFLean.Full.W.CRM17

/-- Reuse the all-geometry cutoff mass estimate, with universal constant 64. -/
theorem CutoffMassStatement_holds : SFLean.Full.Contrib.CRM.CutoffMassStatement :=
  SFLean.Full.W.DEDUP03.CutoffMassStatement_holds

end SFLean.Full.W.CRM17
