module

public import SFLean.W.RESID406.Euclidean
public import SFLean.W.RESID406.Periodic
public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.RESID406
open SFLean.Full.Contrib RESID406

theorem ColoredFieldEnergyStatement_of_residuals
    (hc : RESID311.PeriodicSmoothCoreTransportStatement)
    (hef : EuclideanWeightedFormStatement) (hek : EuclideanWeightedKernelStatement)
    (hpf : PeriodicWeightedFormStatement) (hpk : PeriodicWeightedKernelStatement) :
    RESID4.ColoredFieldEnergyStatement := by
  intro h a ha V hV σ
  cases hgeo : a.q.geometry with
  | container U => exact euclidean_energy hef hek h.1 a ha U hgeo V hV σ
  | torus L => exact periodic_energy hc hpf hpk h.2.1 a ha L hgeo V hV σ

end SFLean.Full.W.RESID406
