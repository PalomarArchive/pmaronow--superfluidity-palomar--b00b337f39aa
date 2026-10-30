module

public import SFLean.Full.Contrib.RESID2.ContainerColor
public import SFLean.W.RESID15.ColorPartialTrace

@[expose] public section

noncomputable section
open Set

namespace SFLean.Full.W.RESID230
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Both container color marginals follow from the represented sector kernel. -/
theorem ContainerColorPartialTraceStatement_holds :
    SFLean.Full.Contrib.RESID2.ContainerColorPartialTraceStatement := by
  intro p _hp _hcontainer J O m σ l d hm hσ _hk hl hv hr j hj
  have hvalid := hv.2.2 j hj
  exact RESID15.color_partial_trace d hm hσ hl j hj
    (THW016.stateValid_spectral hvalid.1)
    (THW016.stateValid_spectral hvalid.2.2.2.1)
    (hr.2.2 j hj).2

end SFLean.Full.W.RESID230
