module

public import SFLean.W.RESID401S.Family
public import SFLean.W.RESID401S.Rows
public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID401S
open Operators Contrib Contrib.CFD Contrib.RESID301 Thermal.Energy

theorem SymmetricContainerTransportStatement_holds :
    SFLean.Full.Contrib.RESID4.SymmetricContainerTransportStatement := by
  intro _ q hp J _ _ _ W hW M _ hsource
  have himage : pointEquiv '' (pointEquiv ⁻¹' SUPC.region q) = SUPC.region q :=
    pointEquiv.image_preimage _
  have hU : IsOpen (SUPC.region q) := by
    rw [← himage]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.isOpenMap
      _ hp.1.1.1
  have hb : Bornology.IsBounded (SUPC.region q) := by
    rw [← himage]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.lipschitzWith.isBounded_image
      hp.1.1.2.1
  change BHYP.KernelEnergyStatement (ambientLaw J)
    (BHYP.euclideanFormDomain (Operators.Direction J)
      (CFD23.coordinateDomain q (radius (energy q)) J))
    (BHYP.scalarForm (ambientLaw J) (fun _ : Operators.Direction J => 1)
      (CFD23.coordinateField J (fieldOnCell W))) (coordinateKernel q J W) M at hsource
  rw [congrArg (BHYP.euclideanFormDomain (Operators.Direction J)) (coordinateDomain_eq q J)] at hsource
  obtain ⟨Q, hQ, hrow⟩ := symmetric_family_of_source (SUPC.region q)
    (radius (energy q)) hU hb
    (BHYP.scalarForm (ambientLaw J) (fun _ : Operators.Direction J => 1)
      (CFD23.coordinateField J (fieldOnCell W))) (coordinateKernel q J W) M
    (coordinateKernel_measurable q hp J W hW)
    (fun t => by
      obtain ⟨B, _, hB⟩ := coordinateKernel_bound q hp J W hW t
      exact ⟨B, hB⟩)
    (coordinateKernel_zero_left q hp J W hW)
    (coordinateKernel_zero_right q hp J W hW)
    (coordinateKernel_covariant q hp J W hW) hsource
  let e := nativeCarrierEquiv q J
  let P := fun t => RESID313.compress e.toLinearIsometry (Q t)
  refine ⟨P, native_family_of_container q J W (CFD08.fieldOnCell_bounded _ W hW) M Q hQ, ?_⟩
  intro t f
  have hact : e (P t.val f) = Q t.val (e f) :=
    RESID313.compress_action e.toLinearIsometry (Q t.val)
      (fun g => e.surjective (Q t.val (e g))) f
  have hr := hrow t (e f)
  rw [← hact] at hr
  exact coordinate_row_transport q J W t f (P t.val f) hr

end SFLean.Full.W.RESID401S
