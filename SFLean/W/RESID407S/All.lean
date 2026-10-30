module

public import SFLean.W.RESID407S.Testing
public import SFLean.W.RESID407S.Total
public import SFLean.W.RESID407S.Zero
public import SFLean.W.RESID407.Assembly

@[expose] public section

namespace SFLean.Full.W.RESID407S

theorem FreeTensorModesStatement_holds :
    SFLean.Full.Contrib.RESID4.FreeTensorModesStatement :=
  SFLean.Full.W.RESID407.FreeTensorModesStatement_of_tensor_nodes
    LocalTensorCoreTestingStatement_holds
    LocalTensorTotalStatement_holds
    ZeroLocalTensorCoreStatement_holds

end SFLean.Full.W.RESID407S
