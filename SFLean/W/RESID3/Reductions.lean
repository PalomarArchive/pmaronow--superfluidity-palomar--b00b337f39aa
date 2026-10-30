module

public import SFLean.Full.Contrib.RESID3.PositiveHeat
public import SFLean.W.RESID202.BridgeTrace
public import SFLean.W.RESID07.BridgeAdapters
public import SFLean.W.RESID219.Closure
public import SFLean.W.CMM07.Density
public import SFLean.W.CMM24.Close
public import SFLean.W.RESID222.Convolution
public import SFLean.W.CMM08.Close

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID3

theorem TorusPositiveHeatKernelStatement_of_PositiveHeatKernelStatement
    (h : SFLean.Full.Contrib.RESID3.PositiveHeatKernelStatement) :
    SFLean.Full.Contrib.RESID220.TorusPositiveHeatKernelStatement := by
  intro hFK L
  exact h hFK (.torus L)

theorem ContainerPositiveHeatKernelStatement_of_PositiveHeatKernelStatement
    (h : SFLean.Full.Contrib.RESID3.PositiveHeatKernelStatement) :
    SFLean.Full.Contrib.RESID220.ContainerPositiveHeatKernelStatement := by
  intro hFK U
  exact h hFK (.container U)

theorem PositiveHeatKernelStatement_of_branches
    (ht : SFLean.Full.Contrib.RESID220.TorusPositiveHeatKernelStatement)
    (hc : SFLean.Full.Contrib.RESID220.ContainerPositiveHeatKernelStatement) :
    SFLean.Full.Contrib.RESID3.PositiveHeatKernelStatement := by
  intro hFK g
  cases g with
  | torus L => exact ht hFK L
  | container U => exact hc hFK U

theorem TorusFiniteFreeTraceStatement_of_oneParticleModes
    (hm : SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement)
    (hd : SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement) :
    SFLean.Full.Contrib.RESID07.TorusFiniteFreeTraceStatement :=
  SFLean.Full.W.RESID07.TorusFiniteFreeTraceStatement_of_finiteBridgeTrace
    (SFLean.Full.W.RESID202.OneParticleFiniteBridgeTraceStatement_of_modes hm hd)

theorem ContainerFiniteFreeTraceStatement_of_oneParticleModes
    (hm : SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement)
    (hd : SFLean.Full.Contrib.RESID202.OneParticleModeDiagonalStatement) :
    SFLean.Full.Contrib.RESID07.ContainerFiniteFreeTraceStatement :=
  SFLean.Full.W.RESID07.ContainerFiniteFreeTraceStatement_of_finiteBridgeTrace
    (SFLean.Full.W.RESID202.OneParticleFiniteBridgeTraceStatement_of_modes hm hd)

theorem ProductCoordinateExpansionStatement_of_CoreProductCoordinatesStatement
    (h : SFLean.Full.Contrib.RESID219.CoreProductCoordinatesStatement) :
    SFLean.Full.Contrib.RESID219.ProductCoordinateExpansionStatement :=
  SFLean.Full.W.RESID219.ProductCoordinateExpansionStatement_of_core h

theorem NativeCoreDensityStatement_of_TorusCoreDensityStatement
    (h : SFLean.Full.Contrib.CMM07.TorusCoreDensityStatement) :
    SFLean.Full.Contrib.CMM07.NativeCoreDensityStatement :=
  SFLean.Full.W.CMM07.NativeCoreDensityStatement_of_torus h

theorem TiltedHalfKernelStatement_of_NativeTiltedHeatActionStatement
    (h : SFLean.Full.Contrib.CMM24.NativeTiltedHeatActionStatement) :
    SFLean.Full.Contrib.CMM24.TiltedHalfKernelStatement :=
  SFLean.Full.W.CMM24.TiltedHalfKernelStatement_of_native h

theorem DistinguishedHalfConvolutionStatement_of_LabelledHalfRowsStatement
    (h : SFLean.Full.Contrib.RESID222.LabelledHalfRowsStatement) :
    SFLean.Full.Contrib.RESID222.DistinguishedHalfConvolutionStatement :=
  SFLean.Full.W.RESID222.DistinguishedHalfConvolutionStatement_of_labelled_rows h

theorem NativeSectorEnergyStatement_of_transport
    (he : SFLean.Full.Contrib.CMM08.EuclideanSectorEnergyTransportStatement)
    (hp : SFLean.Full.Contrib.CMM08.PeriodicSectorEnergyTransportStatement)
    (hFK : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    (a : SFLean.Full.Contrib.CMM.Application) (ha : a.Valid)
    (σ : SFLean.Full.Thermal.Sandwich.Assignment a.q.N (a.nstar + 1)) :
    SFLean.Full.Contrib.CMM08.NativeSectorEnergyStatement a σ := by
  cases hg : a.q.geometry with
  | torus L => exact hp hFK.2.1 a ha L hg σ
  | container U => exact he hFK.1 a ha U hg σ

end SFLean.Full.W.RESID3
