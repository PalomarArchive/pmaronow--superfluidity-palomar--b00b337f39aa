module

public import SFLean.W.CFIX02.SpectralHeat
public import SFLean.W.CFIX02.AmbientSupport

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFIX02
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib
open SFLean.Full.W.THW007

theorem rawKernel_ambient_pairing (h : BHYP.FeynmanKacStatement)
    (U : Set Operators.R3) (hU : IsOpen U)
    (hg : geometryValid (.container (CCAL.pointEquiv ⁻¹' U)))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hn : ∃ u ∈ formDomain (.container (CCAL.pointEquiv ⁻¹' U)) r j univ false, ‖u.1‖ = 1)
    (t : ℝ) (ht : 0 < t) (u w : Scalar (.container (CCAL.pointEquiv ⁻¹' U)) j) :
    (∫ Z : Config j × Config j, star (u Z.1) *
      (CCAL67.rawKernel U r j W t Z.1 Z.2 : ℂ) * w Z.2
      ∂((configLaw (.container (CCAL.pointEquiv ⁻¹' U)) j).prod
        (configLaw (.container (CCAL.pointEquiv ⁻¹' U)) j))) =
      inner ℂ u (CCAL67.labelledHeat (.container (CCAL.pointEquiv ⁻¹' U)) r j W t w) := by
  let cu := labelledCutoff (CCAL.pointEquiv ⁻¹' U) hg r j u
  let cw := labelledCutoff (CCAL.pointEquiv ⁻¹' U) hg r j w
  rw [rawKernel_cutoff_pairing U hg r j W t u w]
  have hp := rawKernel_physical_pairing h U hU hg r j hj W hW hn t ht
    ⟨cu, labelledCutoff_mem (CCAL.pointEquiv ⁻¹' U) hg r j u⟩
    ⟨cw, labelledCutoff_mem (CCAL.pointEquiv ⁻¹' U) hg r j w⟩
  change _ = inner ℂ cu (CCAL67.labelledHeat _ r j W t cw) at hp
  rw [hp, labelled_heat_cutoff (CCAL.pointEquiv ⁻¹' U) hg r j hj W hW hn t ht w]
  exact labelledCutoff_inner_left (CCAL.pointEquiv ⁻¹' U) hg r j u _
    (labelled_heat_mem (CCAL.pointEquiv ⁻¹' U) hg r j hj W hW hn t ht w)

end SFLean.Full.W.CFIX02
