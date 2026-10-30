module

public import SFLean.W.UFK24S.HeatLimit
public import SFLean.W.UFK24.InnerLaplace

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.UFK24S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open SFLean.Full.Contrib.HFKA02 SFLean.Full.W.HFKA02

theorem ProjectedHeatStrongConvergenceStatement_holds :
    SFLean.Full.Contrib.UFK24.ProjectedHeatStrongConvergenceStatement := by
  intro ι _ _ G hG _hb P hP Pₙ hPₙ f t ht
  exact projectedHeat_strong_tendsto hG P hP Pₙ hPₙ t ht f

theorem InnerLaplaceConvergenceStatement_holds :
    SFLean.Full.Contrib.HFKA02.InnerLaplaceConvergenceStatement :=
  SFLean.Full.W.UFK24.InnerLaplaceConvergenceStatement_of_projectedHeat
    ProjectedHeatStrongConvergenceStatement_holds

end SFLean.Full.W.UFK24S
