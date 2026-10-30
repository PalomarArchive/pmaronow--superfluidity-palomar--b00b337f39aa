module

public import SFLean.Full.Contrib.CRM.Insertion
public import SFLean.W.DEDUP07.FrameEnergy

@[expose] public section

noncomputable section

namespace SFLean.Full.W.CRM27
open SFLean.Full.Thermal.Energy

theorem FrameEnergyStatement_holds : SFLean.Full.Contrib.CRM.FrameEnergyStatement := by
  intro p hp ha C hC hins hsmall w hw hbound hcost j hj hmax f hlat hplane
  apply SFLean.Full.W.DEDUP07.FrameEnergyStatement_holds
    p j f w C (5*C) ?_ hC hins hw hbound hcost hj hmax le_rfl hlat hplane
  exact ⟨hp, ha, by linarith, hsmall, w, hw, hbound, hcost⟩

end SFLean.Full.W.CRM27
