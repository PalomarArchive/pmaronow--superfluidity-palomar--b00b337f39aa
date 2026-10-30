module

public import SFLean.Full.Contrib.BHYP.FeynmanKac
public import SFLean.W.CC01.CFK.AfterGenerator

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open SFLean.Full.Operators SFLean.Full.Contrib.BHYP

namespace SFLean.Full.W.BHYP

/-- Equality of all kernel pairings identifies the assumed family with CC01's family. -/
theorem container_family_unique
    (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (P : ℝ → containerSpace N U a →L[ℂ] containerSpace N U a)
    (hK : ∀ t (_ht : 0 < t) (f g : containerSpace N U a),
      inner ℂ g (P t f) =
        ∫ z, Contrib.BHYP.kernelPair (ambientLaw N)
          (Fix2.OP.containerKernel N U a t) f g z ∂((ambientLaw N).prod (ambientLaw N)))
    (t : ℝ) (ht : 0 < t) : P t = CC01.CFK.transition N U a hU hb t := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  exact (hK t ht f g).trans (CC01.CFK.transition_pairing N U a hU hb t ht f g).symm

theorem ContainerKilledEnergyDomainStatement_of_container
    (h : Contrib.BHYP.ContainerFeynmanKacStatement) :
    Contrib.CC01.CFK.ContainerKilledEnergyDomainStatement := by
  intro N hN U a hU hb ha hne g hg
  obtain ⟨P, hK, _, _, _, _, _, hE, _⟩ := h N hN U a hU hb ha hne
  have heq (t : ℝ) (ht : 0 < t) : P t = CC01.CFK.transition N U a hU hb t :=
    container_family_unique N U a hU hb P (fun t ht f g => (hK t ht f g).2) t ht
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g‖^2 - Real.exp (-(0:ℝ)*t) * (inner ℂ g (P t g)).re ≤ C*t := by
    obtain ⟨C, hC, hCt⟩ := hg
    refine ⟨C, hC, fun t ht ht1 => ?_⟩
    simpa only [heq t ht, neg_zero, zero_mul, Real.exp_zero, one_mul] using hCt t ht ht1
  obtain ⟨u, hu, hs⟩ := (hE g).mp hbound
  let v : CC01.CFK.formSubmodule N U a := ⟨u, by
    change u ∈ (CC01.CFK.formSubmodule N U a : Set (ContainerJet N))
    rw [CC01.CFK.formSubmodule_eq]
    exact hu⟩
  exact ⟨v, Subtype.ext hs⟩

theorem ContainerKilledEnergyDomainStatement_holds (h : Contrib.BHYP.FeynmanKacStatement) :
    Contrib.CC01.CFK.ContainerKilledEnergyDomainStatement :=
  ContainerKilledEnergyDomainStatement_of_container h.2.2

/-- The NCRI release can replace S01 by the disclosed scalar foundation. -/
theorem ContainerHeatKernelStatementV2_holds (h : Contrib.BHYP.FeynmanKacStatement) :
    Fix2.OP.ContainerHeatKernelStatementV2 :=
  CC01.CFK.containerHeatKernel_of_killedEnergyDomain
    (ContainerKilledEnergyDomainStatement_holds h)

end SFLean.Full.W.BHYP
