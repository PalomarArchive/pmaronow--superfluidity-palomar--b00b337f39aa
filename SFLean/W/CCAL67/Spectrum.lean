module

public import SFLean.W.CCAL67.Infinite
public import SFLean.W.F2OP007.SpectralData

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL67
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL67
open SFLean.Full.W.THW007

theorem labelled_minmax_exists (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hn : ∃ u ∈ formDomain (.container U) r j univ false, ‖u.1‖ = 1) :
    ∃ v, Operators.IsMinmaxEigenfamily
      (labelledForm (.container U) r j : Set (HilbertJet (.container U) j))
      (labelledEnergy (.container U) j W) (labelledPair (.container U) j W) v :=
  Fix2.OP.minmaxSpectrumV2 _ _ _ (labelled_closed_field hW) (labelled_pairLaws hW)
    (labelled_compact _ hg r j) (labelled_infinite U hg r j hj hn)

theorem labelled_levels_tendsto (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hn : ∃ u ∈ formDomain (.container U) r j univ false, ‖u.1‖ = 1) :
    Tendsto (fun k => (Operators.minmax Operators.scalar
      (labelledForm (.container U) r j : Set (HilbertJet (.container U) j))
      (labelledEnergy (.container U) j W) k).toReal) atTop atTop :=
  F2OP007.minmax_tendsto_atTop _ _ _ (labelled_closed_field hW) (labelled_pairLaws hW)
    (labelled_compact _ hg r j) (labelled_infinite U hg r j hj hn)

/-- The bounded-field labelled minmax problem has the full ordered weak spectrum. -/
theorem labelled_spectrum (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (W : Point → ℝ) (hW : boundedField W)
    (hn : ∃ u ∈ formDomain (.container U) r j univ false, ‖u.1‖ = 1) :
    ∃ E : ℕ → ℝ, ∃ v : ℕ → Jet (.container U) j,
      Monotone E ∧ Tendsto E atTop atTop ∧
      Orthonormal ℂ (fun k => (v k).1) ∧
      closure (Submodule.span ℂ (range (fun k => (v k).1)) :
        Set (Scalar (.container U) j)) = scalarCarrier (.container U) r j false ∧
      (∀ k, minmaxOn (formDomain (.container U) r j univ false) (fieldEnergy W) k =
        (E k : EReal)) ∧
      (∀ k, v k ∈ formDomain (.container U) r j univ false ∧
        ∀ u ∈ formDomain (.container U) r j univ false,
          formPair W u (v k) = (E k : ℂ) * inner ℂ u.1 (v k).1) ∧
      ∀ t, 0 < t → ∀ u w : Scalar (.container U) j,
        HasSum (fun k => (Real.exp (-t * E k) : ℂ) *
          inner ℂ u (v k).1 * inner ℂ (v k).1 w)
          (inner ℂ u (labelledHeat (.container U) r j W t w)) := by
  let g : Geometry := .container U
  let D : Set (HilbertJet g j) := labelledForm g r j
  let q := labelledEnergy g j W
  let b := labelledPair g j W
  let z := Operators.spectralJets D q b
  let E := fun k => (Operators.minmax Operators.scalar D q k).toReal
  let v := fun k => jetEquiv g j (z k)
  have hs := Operators.spectralJets_spec D q b
    (labelled_minmax_exists U hg r j hj W hW hn)
  have hE := labelled_levels_tendsto U hg r j hj W hW hn
  refine ⟨E, v, hs.2.2.2.2.1, hE, hs.2.2.1, ?_, ?_, ?_, ?_⟩
  · have hc := congrArg (fun A : Submodule ℂ (Scalar g j) =>
      (A : Set (Scalar g j))) hs.2.2.2.1
    exact hc.trans (labelled_physical_carrier g r j)
  · intro k
    rw [← labelled_minmax_eq g r j W k]
    exact (EReal.coe_toReal (hs.1 k).2 (hs.1 k).1).symm
  · intro k
    refine ⟨hs.2.1 k, ?_⟩
    intro u hu
    have hm : (jetEquiv g j).symm u ∈ D := by
      change jetEquiv g j ((jetEquiv g j).symm u) ∈ formDomain g r j univ false
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu
    simpa only [b, labelledPair, THX001.scalar_jetEquiv,
      ContinuousLinearEquiv.apply_symm_apply] using
      hs.2.2.2.2.2 k ((jetEquiv g j).symm u) hm
  · intro t ht u w
    have hcoeff : Tendsto (fun k => (Real.exp (-t * E k) : ℂ)) atTop (𝓝 0) := by
      have he := Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ht)).mpr hE)
      exact Complex.continuous_ofReal.tendsto 0 |>.comp he
    have hsum := F2OP007.diagonal_series_summable
      (fun k => Operators.scalar (z k)) hs.2.2.1 _ hcoeff
    have h := ((hsum.hasSum.mapL (ContinuousLinearMap.apply ℂ _ w)).mapL
      (innerSL ℂ u))
    convert h using 1
    · ext k
      simp only [ContinuousLinearMap.apply_apply, smul_apply, InnerProductSpace.rankOne_apply,
        innerSL_apply_apply, inner_smul_right, smul_smul]
      change _ = (Real.exp (-t * E k) : ℂ) * inner ℂ (v k).1 w * inner ℂ u (v k).1
      ring
    · rfl

end SFLean.Full.W.CCAL67
