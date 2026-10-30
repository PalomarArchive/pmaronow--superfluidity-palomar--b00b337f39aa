module

public import SFLean.Full.Contrib.CRM.OpenDomain
public import SFLean.W.CRM.Geometry

@[expose] public section

noncomputable section
namespace SFLean.Full.W.CRM
open SFLean.Full.Contrib.CRM

theorem FlatLawStatement_holds : SFLean.Full.Contrib.CRM.FlatLawStatement := by
  intro U j
  have h := (SFLean.Full.W.MGX077.startAmbient_preserving j).comp
    (MeasureTheory.MeasurePreserving.mk (by unfold SFLean.Full.Contrib.ARM.toStart; fun_prop)
      (ConfigurationLawStatement_holds U j))
  exact h

end SFLean.Full.W.CRM
