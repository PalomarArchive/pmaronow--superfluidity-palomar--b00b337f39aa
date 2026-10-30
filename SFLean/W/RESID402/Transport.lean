module

public import SFLean.Full.Contrib.RESID402.Residuals
public import SFLean.W.RESID303.Coefficients

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID402
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23 SFLean.Full.Contrib.RESID303
open SFLean.Full.Contrib.RESID402

theorem ProjectedContainerTransportStatement_of_residuals
    (hform : ProjectedFormConstructionStatement)
    (hkernel : ProjectedWeakKernelStatement) :
    SFLean.Full.Contrib.RESID4.ProjectedContainerTransportStatement := by
  intro hfk hcore q hp n hn hne b W hW
  obtain ⟨M, hM, hcoord⟩ :=
    SFLean.Full.W.CFD23.coordinateKernel_energy hfk q hp (radius (CFD.energy q)) (n+1) W hW
  obtain ⟨P, hP⟩ := hform hcore q hp n hn hne b W hW M hM hcoord
  refine ⟨M, P, hM, hP, ?_⟩
  intro hrow f
  obtain ⟨z, hz, hpair⟩ := hkernel hcore q hp n hn hne b W hW M hM hcoord P hP hrow f
  have heq : z = P ((CFD.energy q).T⁻¹/2) f := by
    apply ext_inner_left ℂ
    intro g
    exact hpair g
  simpa only [heq] using hz

theorem ProjectedCoefficientsStatement_of_residuals
    (hform : ProjectedFormConstructionStatement)
    (hkernel : ProjectedWeakKernelStatement) :
    SFLean.Full.Contrib.CFD23.ProjectedCoefficientsStatement :=
  SFLean.Full.W.RESID303.ProjectedCoefficientsStatement_of_energyTransport
    (ProjectedContainerTransportStatement_of_residuals hform hkernel)

end SFLean.Full.W.RESID402
