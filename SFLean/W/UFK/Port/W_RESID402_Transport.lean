module

public import SFLean.W.RESID402.Transport
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD23_Residuals
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_RESID4_Native
public import SFLean.W.UFK.Port.W_CFD23_Kernel
public import SFLean.W.UFK.Port.W_RESID303_Coefficients

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID402


set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23 SFLean.Full.Contrib.RESID303
open SFLean.Full.Contrib.RESID402

theorem P_W_RESID402_ProjectedContainerTransportStatement_of_residuals
    (hform : _root_.SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (hkernel : _root_.SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_RESID4_ProjectedContainerTransportStatement := by
  intro hfk hcore q hp n hn hne b W hW
  obtain ⟨M, hM, hcoord⟩ :=
    SFLean.Full.W.UFK.P_W_CFD23_coordinateKernel_energy hfk q hp (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) (n+1) W hW
  obtain ⟨P, hP⟩ := hform hcore q hp n hn hne b W hW M hM hcoord
  refine ⟨M, P, hM, hP, ?_⟩
  intro hrow f
  obtain ⟨z, hz, hpair⟩ := hkernel hcore q hp n hn hne b W hW M hM hcoord P hP hrow f
  have heq : z = P ((_root_.SFLean.Full.Contrib.CFD.energy q).T⁻¹/2) f := by
    apply _root_.ext_inner_left ℂ
    intro g
    exact hpair g
  simpa only [heq] using hz

theorem P_W_RESID402_ProjectedCoefficientsStatement_of_residuals
    (hform : _root_.SFLean.Full.Contrib.RESID402.ProjectedFormConstructionStatement)
    (hkernel : _root_.SFLean.Full.Contrib.RESID402.ProjectedWeakKernelStatement) :
    SFLean.Full.Contrib.UFK.P_Contrib_CFD23_ProjectedCoefficientsStatement :=
  SFLean.Full.W.UFK.P_W_RESID303_ProjectedCoefficientsStatement_of_energyTransport
    (SFLean.Full.W.UFK.P_W_RESID402_ProjectedContainerTransportStatement_of_residuals hform hkernel)

end SFLean.Full.W.UFK
