module

public import SFLean.W.RESID406.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_RESID4_Native
public import SFLean.W.UFK.Port.W_RESID406_Euclidean
public import SFLean.W.UFK.Port.W_RESID406_Periodic

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID406


set_option autoImplicit false

open SFLean.Full.Contrib RESID406

theorem P_W_RESID406_ColoredFieldEnergyStatement_of_residuals
    (hc : _root_.SFLean.Full.Contrib.RESID311.PeriodicSmoothCoreTransportStatement)
    (hef : _root_.SFLean.Full.Contrib.RESID406.EuclideanWeightedFormStatement) (hek : _root_.SFLean.Full.Contrib.RESID406.EuclideanWeightedKernelStatement)
    (hpf : _root_.SFLean.Full.Contrib.RESID406.PeriodicWeightedFormStatement) (hpk : _root_.SFLean.Full.Contrib.RESID406.PeriodicWeightedKernelStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_RESID4_ColoredFieldEnergyStatement := by
  intro h a ha V hV σ
  cases hgeo : a.q.geometry with
  | container U => exact SFLean.Full.W.UFK.P_W_RESID406_euclidean_energy hef hek h.1 a ha U hgeo V hV σ
  | torus L => exact SFLean.Full.W.UFK.P_W_RESID406_periodic_energy hc hpf hpk h.2 a ha L hgeo V hV σ

end SFLean.Full.W.UFK
