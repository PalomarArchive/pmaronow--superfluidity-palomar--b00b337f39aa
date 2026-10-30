module

public import SFLean.W.CFIX02.Ambient
public import SFLean.W.UFK.Base
public import SFLean.W.UFK.Port.W_CFIX02_SpectralHeat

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

theorem P_W_CFIX02_rawKernel_ambient_pairing (h : SFLean.Full.Contrib.UFK.BasisStatement)
    (U : _root_.Set _root_.SFLean.Full.Operators.R3) (hU : _root_.IsOpen U)
    (hg : _root_.SFLean.Full.Thermal.Energy.geometryValid (.container (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U)))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (W : _root_.SFLean.Full.Thermal.Energy.Point → ℝ) (hW : _root_.SFLean.Full.Thermal.Energy.boundedField W)
    (hn : ∃ u ∈ _root_.SFLean.Full.Thermal.Energy.formDomain (.container (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U)) r j _root_.Set.univ _root_.Bool.false, ‖u.1‖ = 1)
    (t : ℝ) (ht : 0 < t) (u w : _root_.SFLean.Full.Thermal.Energy.Scalar (.container (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U)) j) :
    (∫ Z : _root_.SFLean.Full.Thermal.Energy.Config j × _root_.SFLean.Full.Thermal.Energy.Config j, _root_.Star.star (u Z.1) *
      (_root_.SFLean.Full.Contrib.CCAL67.rawKernel U r j W t Z.1 Z.2 : ℂ) * w Z.2
      ∂((_root_.SFLean.Full.Thermal.Energy.configLaw (.container (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U)) j).prod
        (_root_.SFLean.Full.Thermal.Energy.configLaw (.container (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U)) j))) =
      _root_.Inner.inner ℂ u (_root_.SFLean.Full.Contrib.CCAL67.labelledHeat (.container (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U)) r j W t w) := by
  let cu := _root_.SFLean.Full.W.CFIX02.labelledCutoff (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U) hg r j u
  let cw := _root_.SFLean.Full.W.CFIX02.labelledCutoff (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U) hg r j w
  rw [_root_.SFLean.Full.W.CFIX02.rawKernel_cutoff_pairing U hg r j W t u w]
  have hp := SFLean.Full.W.UFK.P_W_CFIX02_rawKernel_physical_pairing h U hU hg r j hj W hW hn t ht
    ⟨cu, _root_.SFLean.Full.W.CFIX02.labelledCutoff_mem (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U) hg r j u⟩
    ⟨cw, _root_.SFLean.Full.W.CFIX02.labelledCutoff_mem (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U) hg r j w⟩
  change _ = _root_.Inner.inner ℂ cu (_root_.SFLean.Full.Contrib.CCAL67.labelledHeat _ r j W t cw) at hp
  rw [hp, _root_.SFLean.Full.W.CFIX02.labelled_heat_cutoff (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U) hg r j hj W hW hn t ht w]
  exact _root_.SFLean.Full.W.CFIX02.labelledCutoff_inner_left (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U) hg r j u _
    (_root_.SFLean.Full.W.CFIX02.labelled_heat_mem (_root_.SFLean.Full.Contrib.CCAL.pointEquiv ⁻¹' U) hg r j hj W hW hn t ht w)

end SFLean.Full.W.UFK
