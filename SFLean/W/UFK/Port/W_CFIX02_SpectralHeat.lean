module

public import SFLean.W.CFIX02.SpectralHeat
public import SFLean.W.UFK.Base
public import SFLean.W.UFK.Port.W_CFIX02_FieldTransport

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

theorem P_W_CFIX02_rawKernel_physical_pairing (h : SFLean.Full.Contrib.UFK.BasisStatement)
    (U : Set Operators.R3) (hU : IsOpen U)
    (hg : geometryValid (.container (CCAL.pointEquiv ⁻¹' U)))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hn : ∃ u ∈ formDomain (.container (CCAL.pointEquiv ⁻¹' U)) r j univ false, ‖u.1‖ = 1)
    (t : ℝ) (ht : 0 < t)
    (u w : Operators.physicalSpace
      (CCAL67.labelledForm (.container (CCAL.pointEquiv ⁻¹' U)) r j :
        Set (HilbertJet (.container (CCAL.pointEquiv ⁻¹' U)) j))) :
    (∫ Z : Config j × Config j, star (u.val Z.1) *
      (CCAL67.rawKernel U r j W t Z.1 Z.2 : ℂ) * w.val Z.2
      ∂((configLaw (.container (CCAL.pointEquiv ⁻¹' U)) j).prod
        (configLaw (.container (CCAL.pointEquiv ⁻¹' U)) j))) =
      inner ℂ u.val (CCAL67.labelledHeat (.container (CCAL.pointEquiv ⁻¹' U)) r j W t w.val) := by
  obtain ⟨M, _, P, hp, hz, ha, hc, hsa, hbound, hcrit, hd⟩ :=
    SFLean.Full.W.UFK.P_W_CFIX02_nativeKernelEnergy h U hU
      (by
        rw [← CCAL.pointEquiv.image_preimage U]
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.lipschitzWith.isBounded_image hg.1.2.1) r j W hW
  have he := native_family_eq_heat (CCAL.pointEquiv ⁻¹' U) hg r j hj W hW hn P M
    ⟨hz, ha, hc, hsa, hbound⟩ (fun f hf => (hcrit f).mp hf) hd t ht w
  exact (hp t ht w u).2.symm.trans (congrArg (inner ℂ u.val) he)

end SFLean.Full.W.UFK
