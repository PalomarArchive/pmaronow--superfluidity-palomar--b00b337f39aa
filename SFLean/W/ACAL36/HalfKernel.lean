module

public import SFLean.W.ACAL36.Kernel
public import SFLean.W.ACAL36.Heat

@[expose] public section

noncomputable section

namespace SFLean.Full.W.ACAL36
open SFLean.Full.Thermal.Energy SFLean.Full.Fix2.THM1

theorem HalfKernelSquareRootStatementV2_of_summable
    (p : Parameters) (d : ThermalData p.geometry)
    (hd : GibbsCertificationStatementV2 p d)
    (hs : Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k))) :
    HalfKernelSquareRootStatementV2 p d := by
  have hv := (hd.2.2.1 p.N hd.2.2.2.2 _ zeroField_bounded).2.1
  exact squareRoot_kernel_of_summable (THW016.stateValid_spectral hv) hs

theorem HalfKernelStatement_of_trace
    (ht : SFLean.Full.Contrib.ACAL36.DoubledTemperatureTraceStatement) :
    SFLean.Full.Contrib.ACAL.HalfKernelStatement := by
  intro p d hp hd
  exact HalfKernelSquareRootStatementV2_of_summable p d hd
    (sqrt_gibbs_weights_summable p d hp hd (ht p hp hd.2.2.2.2))

end SFLean.Full.W.ACAL36
