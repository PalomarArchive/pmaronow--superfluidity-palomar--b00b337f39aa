module

public import SFLean.W.RESID228.Readout
public import SFLean.W.RESID228.Domain

@[expose] public section

namespace SFLean.Full.W.RESID228

theorem ContainerSectorKineticReadoutStatement_holds :
    SFLean.Full.Contrib.RESID2.ContainerSectorKineticReadoutStatement :=
  ContainerSectorKineticReadoutStatement_of_slicedColorForm ContainerSlicedColorFormStatement_holds

end SFLean.Full.W.RESID228
