module

public import SFLean.Full.Slabs.Elementary
public import SFLean.W.SLW032.Measurable
public import SFLean.W.SLW032.Finite
public import SFLean.W.SLW039.KernelSymmetry
public import SFLean.W.SLW041.Composition
public import SFLean.W.SLW050.Marginal

@[expose] public section

namespace SFLean.Full.W.SLX008

theorem EverySlabMarginalStatement_holds :
    SFLean.Full.Slabs.EverySlabMarginalStatement :=
  SFLean.Full.W.SLW050.MarginalIntegrationNodeStatement_holds
    SFLean.Full.Slabs.schedule
    SFLean.Full.W.SLW032.RawSlabMeasurableStatement_holds
    SFLean.Full.W.SLW032.RawSlabFiniteStatement_holds
    SFLean.Full.W.SLW041.KernelCompositionStatement_holds
    SFLean.Full.W.SLW039.KernelSymmetryStatement_holds

end SFLean.Full.W.SLX008
