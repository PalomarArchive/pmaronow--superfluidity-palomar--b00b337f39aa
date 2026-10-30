module

public import SFLean.W.CFIX02.FieldTransport
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CFIX02


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib
open SFLean.Full.W.THW007

theorem P_W_CFIX02_nativeKernelEnergy (h : SFLean.Full.Contrib.UFK.BasisStatement)
    (U : Set Operators.R3) (hU : IsOpen U) (hb : Bornology.IsBounded U) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (hW : boundedField W) :
    ∃ M : ℝ, 0 ≤ M ∧ BHYP.KernelEnergyStatement
      (configLaw (.container (CCAL.pointEquiv ⁻¹' U)) j)
      (CCAL67.labelledForm (.container (CCAL.pointEquiv ⁻¹' U)) r j :
        Set (HilbertJet (.container (CCAL.pointEquiv ⁻¹' U)) j))
      (CCAL67.labelledEnergy (.container (CCAL.pointEquiv ⁻¹' U)) j W)
      (fun t X Y => (CCAL67.rawKernel U r j W t.val X Y : ℂ)) M := by
  let g : Geometry := .container (CCAL.pointEquiv ⁻¹' U)
  let : SigmaFinite (pointLaw g) := THW018.pointLaw_sigmaFinite g
  let : SigmaFinite (configLaw g j) := by unfold configLaw; infer_instance
  obtain ⟨M, hM0, hM⟩ := CCAL67.flatPotential_bound j W hW
  refine ⟨M, hM0, ?_⟩
  apply CRM08.kernelEnergy_transport (configLaw g j) (BHYP.euclideanLaw (Direction j))
    (CCAL67.labelledForm g r j : Set (HilbertJet g j))
    (BHYP.euclideanFormDomain (Direction j) (Operators.containerAllowed j U r))
    (CCAL67.labelledEnergy g j W)
    (BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1) (CCAL67.flatPotential j W))
    (fun t X Y => (CCAL67.rawKernel U r j W t.val X Y : ℂ))
    (BHYP.euclideanKernel (Direction j) (fun _ => 1)
      (Operators.containerAllowed j U r) (CCAL67.flatPotential j W))
    M (CCAL54.scalarTransport j) (coordinateJet_images U r j)
  · intro u hu
    exact ⟨coordinateJet U j u, (coordinateJet_domain U r j u).mp hu,
      coordinateJet_scalar U j u, coordinateJet_energy U j W u⟩
  · intro t f v hi
    refine CRM08.kernelPair_transport (configLaw g j) (BHYP.euclideanLaw (Direction j))
      (CCAL54.ambientEquiv j) (CCAL54.ambient_preserving j)
      (CCAL54.scalarTransport j) ?_ _ _ ?_ f v hi
    · intro a
      have hp := (CCAL54.ambient_preserving j).quasiMeasurePreserving.ae_eq_comp
        (CFIX.scalarTransport_rep j a)
      filter_upwards [hp] with X hX
      exact hX
    · intro X Y
      simp only [CCAL67.rawKernel, dif_pos t.property]
      rfl
  · exact h.1 j (fun _ => 1) (rates13_unit j)
      (Operators.containerAllowed j U r) (Operators.containerGeometry j U r hU).1
      (FOX003.containerAllowed_bounded j U r hb)
      (CCAL67.flatPotential j W) (CCAL67.flatPotential_measurable j W hW) M hM0 hM

end SFLean.Full.W.UFK
