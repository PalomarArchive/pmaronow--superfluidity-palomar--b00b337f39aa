module

public import SFLean.W.CC01.Adapter.Encoding

@[expose] public section

namespace SFLean.Full.W.CC01

theorem PointwiseAdapterStatement_holds :
    SFLean.Full.Contrib.CC01.Adapter.PointwiseAdapterStatement :=
  Adapter.Complete.pointwise

theorem AdapterConstructionStatementV2_holds :
    SFLean.Full.Fix2.LTOR.AdapterConstructionStatementV2 :=
  Adapter.adapterConstruction_of_pointwise Adapter.Complete.pointwise

end SFLean.Full.W.CC01
