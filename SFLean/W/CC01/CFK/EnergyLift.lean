module

public import SFLean.Full.Contrib.CC01.CFK.EnergyDomain
public import SFLean.W.CC01.CFK.DenseLaplace

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open SFLean.Full.Defs SFLean.Full.Operators

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

theorem laplaceLift_of_killedEnergyDomain (henergy : ContainerKilledEnergyDomainStatement) :
    ContainerLaplaceLiftStatement := by
  intro N hN U a hU hb ha hne f
  apply henergy N hN U a hU hb ha hne
  refine ⟨2 * Real.exp 1 * ‖f‖ ^ 2, by positivity, ?_⟩
  intro t ht ht1
  calc
    _ ≤ (2 * Real.exp 1) * t * ‖f‖ ^ 2 :=
      laplace_defect_bound N hN U a hU hb ha hne f t ht.le ht1
    _ = _ := by ring

theorem coreLaplaceLift_of_killedEnergyDomain (henergy : ContainerKilledEnergyDomainStatement) :
    ContainerCoreLaplaceLiftStatement :=
  coreLaplaceLift_of_lift (laplaceLift_of_killedEnergyDomain henergy)

end SFLean.Full.W.CC01.CFK
