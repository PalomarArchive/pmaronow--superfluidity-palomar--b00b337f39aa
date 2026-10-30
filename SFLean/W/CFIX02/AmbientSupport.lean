module

public import SFLean.W.CCAL67.Spectrum
public import SFLean.W.CCAL67.Integrability
public import SFLean.W.CFIX02.Series
public import SFLean.W.CFIX02.Support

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

theorem labelled_heat_series_summable (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hn : ∃ u ∈ formDomain (.container U) r j univ false, ‖u.1‖ = 1)
    (t : ℝ) (ht : 0 < t) :
    let D : Set (HilbertJet (.container U) j) := CCAL67.labelledForm (.container U) r j
    let q := CCAL67.labelledEnergy (.container U) j W
    let b := CCAL67.labelledPair (.container U) j W
    Summable (fun k => (Real.exp (-t * (Operators.minmax Operators.scalar D q k).toReal) : ℂ) •
      InnerProductSpace.rankOne ℂ (Operators.scalar (Operators.spectralJets D q b k))
        (Operators.scalar (Operators.spectralJets D q b k))) := by
  dsimp only
  have hs := Operators.spectralJets_spec _ _ _
    (CCAL67.labelled_minmax_exists U hg r j hj W hW hn)
  apply F2OP007.diagonal_series_summable _ hs.2.2.1
  have hE := CCAL67.labelled_levels_tendsto U hg r j hj W hW hn
  have h := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ht)).mpr hE)
  exact Complex.continuous_ofReal.tendsto 0 |>.comp h

theorem labelled_heat_mem (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hn : ∃ u ∈ formDomain (.container U) r j univ false, ‖u.1‖ = 1)
    (t : ℝ) (ht : 0 < t) (f : Scalar (.container U) j) :
    CCAL67.labelledHeat (.container U) r j W t f ∈ Operators.physicalSpace
      (CCAL67.labelledForm (.container U) r j : Set (HilbertJet (.container U) j)) := by
  have hs := Operators.spectralJets_spec _ _ _
    (CCAL67.labelled_minmax_exists U hg r j hj W hW hn)
  apply Fix2.OP.rankOneSeriesMem _ (Submodule.isClosed_topologicalClosure _) _ _ _
    (labelled_heat_series_summable U hg r j hj W hW hn t ht) f
  intro k
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, hs.2.1 k, rfl⟩)

theorem labelled_heat_cutoff (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hn : ∃ u ∈ formDomain (.container U) r j univ false, ‖u.1‖ = 1)
    (t : ℝ) (ht : 0 < t) (f : Scalar (.container U) j) :
    CCAL67.labelledHeat (.container U) r j W t (labelledCutoff U hg r j f) =
      CCAL67.labelledHeat (.container U) r j W t f := by
  have hs := Operators.spectralJets_spec _ _ _
    (CCAL67.labelled_minmax_exists U hg r j hj W hW hn)
  have hsum := labelled_heat_series_summable U hg r j hj W hW hn t ht
  unfold CCAL67.labelledHeat Operators.heatOperator
  rw [tsum_apply hsum, tsum_apply hsum]
  apply tsum_congr
  intro k
  simp only [ContinuousLinearMap.smul_apply, InnerProductSpace.rankOne_apply]
  rw [labelledCutoff_inner_right U hg r j f _ (Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨_, hs.2.1 k, rfl⟩))]

theorem rawKernel_cutoff_pairing (U : Set Operators.R3)
    (hg : geometryValid (.container (CCAL.pointEquiv ⁻¹' U)))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ)
    (u w : Scalar (.container (CCAL.pointEquiv ⁻¹' U)) j) :
    (∫ Z : Config j × Config j, star (u Z.1) *
      (CCAL67.rawKernel U r j W t Z.1 Z.2 : ℂ) * w Z.2
      ∂((configLaw (.container (CCAL.pointEquiv ⁻¹' U)) j).prod
        (configLaw (.container (CCAL.pointEquiv ⁻¹' U)) j))) =
    (∫ Z : Config j × Config j, star (labelledCutoff (CCAL.pointEquiv ⁻¹' U) hg r j u Z.1) *
      (CCAL67.rawKernel U r j W t Z.1 Z.2 : ℂ) *
      labelledCutoff (CCAL.pointEquiv ⁻¹' U) hg r j w Z.2
      ∂((configLaw (.container (CCAL.pointEquiv ⁻¹' U)) j).prod
        (configLaw (.container (CCAL.pointEquiv ⁻¹' U)) j))) := by
  let g : Geometry := .container (CCAL.pointEquiv ⁻¹' U)
  let : SigmaFinite (pointLaw g) := THW018.pointLaw_sigmaFinite g
  let : SigmaFinite (configLaw g j) := by unfold configLaw; infer_instance
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (labelledCutoff_rep (CCAL.pointEquiv ⁻¹' U) hg r j u),
    Measure.quasiMeasurePreserving_snd.ae
      (labelledCutoff_rep (CCAL.pointEquiv ⁻¹' U) hg r j w)] with Z hu hw
  by_cases hx : Z.1 ∈ allowed g r j univ
  · by_cases hy : Z.2 ∈ allowed g r j univ
    · rw [hu, hw, indicator_of_mem hx, indicator_of_mem hy]
    · simp only [CCAL67.rawKernel_support U r j W t Z.1 Z.2 (Or.inr hy),
        Complex.ofReal_zero, mul_zero, zero_mul]
  · simp only [CCAL67.rawKernel_support U r j W t Z.1 Z.2 (Or.inl hx),
      Complex.ofReal_zero, mul_zero, zero_mul]

end SFLean.Full.W.CFIX02
