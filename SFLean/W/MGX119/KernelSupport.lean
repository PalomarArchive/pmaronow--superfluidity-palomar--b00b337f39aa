module

public import SFLean.Full.Magnetic.SpectralNodes
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX119
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem project_representative (p : Problem) (X : State p) :
    Paths.projectConfiguration p.N p.M (Paths.representative p.N p.M X) = X := by
  ext i c
  exact (QuotientAddGroup.equivIcoMod p.M.property 0).left_inv (X i c)

theorem kernel_zero_left (p : Problem) (β : Duration) (X Y : State p)
    (hX : X ∉ p.domain) : kernel p β X Y = 0 := by
  apply integral_eq_zero_of_ae
  have hend := Measure.ae_smul_measure
    (Paths.OAIBridge.euclidean_endpoint p.N β
      (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)).2
    (Paths.endpointWeight p.N β
      (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y))
  filter_upwards [hend] with x hx
  have hsurv : x ∉ {x : Paths.ContainerPath p.N | ∀ s,
      Paths.projectConfiguration p.N p.M (x s) ∈ p.domain} := by
    intro h
    have hz := h Paths.zeroTime
    rw [hx.1, project_representative] at hz
    exact hX hz
  exact Set.indicator_of_notMem hsurv _

theorem symKernel_zero_left (p : Problem) (β : Duration) (X Y : State p)
    (hX : X ∉ p.domain) : symKernel p β X Y = 0 := by
  simp [symKernel, kernel_zero_left p β X _ hX]

theorem kernelOperator_supported (p : Problem) (β : Duration)
    (A : Hilbert p →L[ℂ] Hilbert p) (hA : symKernelSpec p β A) (f : Hilbert p) :
    Supported (Operators.torusLaw p.N p.M) p.domain (A f) := by
  filter_upwards [(hA f).2] with X hX
  intro hout
  rw [hX]
  simp only [symKernel_zero_left p β X _ hout, zero_mul, integral_zero]

theorem boseTransition_supported (p : Problem) (β : Duration)
    (hA : symKernelSpec p β (boseTransition p β)) (f : Hilbert p) :
    Supported (Operators.torusLaw p.N p.M) p.domain (boseTransition p β f) :=
  kernelOperator_supported p β (boseTransition p β) hA f

theorem kernelOperator_eq_zero_of_domain_empty (p : Problem) (β : Duration)
    (A : Hilbert p →L[ℂ] Hilbert p) (hA : symKernelSpec p β A)
    (hempty : p.domain = ∅) : A = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  change A f = 0
  apply Lp.ext
  filter_upwards [(hA f).2, Lp.coeFn_zero ℂ 2 (Operators.torusLaw p.N p.M)] with X hX h0
  simpa only [hempty, Measure.restrict_empty, integral_zero_measure, h0, Pi.zero_apply] using hX

theorem boseTransition_mem_physicalSpace_of_domain_empty (p : Problem) (β : Duration)
    (hA : symKernelSpec p β (boseTransition p β)) (hempty : p.domain = ∅) (f : Hilbert p) :
    boseTransition p β f ∈ Operators.physicalSpace (symFormDomain p) := by
  rw [kernelOperator_eq_zero_of_domain_empty p β _ hA hempty]
  exact Submodule.zero_mem _

end SFLean.Full.W.MGX119
