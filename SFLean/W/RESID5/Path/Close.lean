module

public import SFLean.W.RESID5.Path.Pairing
public import SFLean.W.RESID5.Path.KernelEq

@[expose] public section

namespace SFLean.Full.W.RESID5.Path

theorem TorusPathPairingStatement_holds :
    SFLean.Full.Contrib.RESID4.TorusPathPairingStatement :=
  TorusPathPairingStatement_of_kernel torusKilledKernelDictionary_holds

end SFLean.Full.W.RESID5.Path
