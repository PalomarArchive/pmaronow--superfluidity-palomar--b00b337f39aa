module

public import SFLean.W.CFIX02.HeatIdentification
public import SFLean.W.CFIX02.FieldTransport
public import SFLean.W.CCAL67.Spectrum
public import SFLean.W.CFIX02.Series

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

theorem native_family_eq_heat (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hn : ∃ u ∈ formDomain (.container U) r j univ false, ‖u.1‖ = 1)
    (P : ℝ → Operators.physicalSpace
      (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j)) →L[ℂ]
      Operators.physicalSpace
        (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j)))
    (M : ℝ) (hP : HFKA05.HeatEvolutionStatement P M)
    (hcrit : ∀ f : Operators.physicalSpace
      (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j)),
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖f‖^2 - Real.exp (-M*t) * (inner ℂ f (P t f)).re ≤ C*t) →
      ∃ u ∈ CCAL67.labelledForm (.container U) r j,
        Operators.scalar u = (f : Scalar (.container U) j))
    (hderiv : ∀ u ∈ CCAL67.labelledForm (.container U) r j,
      ∀ f : Operators.physicalSpace
        (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j)),
      Operators.scalar u = (f : Scalar (.container U) j) →
      Tendsto (fun t : ℝ => t⁻¹ * (‖f‖^2 - (inner ℂ f (P t f)).re))
        (𝓝[>] 0) (𝓝 (CCAL67.labelledEnergy (.container U) j W u)))
    (t : ℝ) (ht : 0 < t) (f : Operators.physicalSpace
      (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j))) :
    (P t f : Scalar (.container U) j) =
      CCAL67.labelledHeat (.container U) r j W t (f : Scalar (.container U) j) := by
  exact form_family_eq_heat (CCAL67.labelledForm (.container U) r j)
    (CCAL67.labelledEnergy (.container U) j W) (CCAL67.labelledPair (.container U) j W)
    (CCAL67.labelled_pairLaws (g := .container U) (r := r) (j := j) hW)
    (CCAL67.labelled_minmax_exists U hg r j hj W hW hn)
    (CCAL67.labelled_levels_tendsto U hg r j hj W hW hn)
    P M hP hcrit hderiv t ht f

theorem rawKernel_physical_pairing (h : BHYP.FeynmanKacStatement)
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
    nativeKernelEnergy h U hU r j W hW
  have he := native_family_eq_heat (CCAL.pointEquiv ⁻¹' U) hg r j hj W hW hn P M
    ⟨hz, ha, hc, hsa, hbound⟩ (fun f hf => (hcrit f).mp hf) hd t ht w
  exact (hp t ht w u).2.symm.trans (congrArg (inner ℂ u.val) he)

end SFLean.Full.W.CFIX02
