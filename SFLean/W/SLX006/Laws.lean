module

public import SFLean.W.SLW033.ProductDisintegration
public import SFLean.W.SLW035.SlabProjection
public import SFLean.W.SLW047.CutLaws

@[expose] public section

namespace SFLean.Full.W.SLX006

theorem CutProjectionStatement_holds : SFLean.Full.Slabs.CutProjectionStatement :=
  SLW047.CutProjectionNodeStatement_holds
    SLW033.RawSlabMeasurableStatement_holds SLW033.RawSlabFiniteStatement_holds

theorem PairFactorizationStatement_holds : SFLean.Full.Slabs.PairFactorizationStatement :=
  SLW035.pairFactorization_of_disintegration SLW033.ProductDisintegrationStatement_holds

end SFLean.Full.W.SLX006
