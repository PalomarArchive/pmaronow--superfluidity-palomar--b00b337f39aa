module

public import SFLean.W.AMM19.Multiplier

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.AMM19
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.AMM

theorem GradientOperatorStatement_holds :
    SFLean.Full.Contrib.AMM.GradientOperatorStatement := by
  intro a ha
  obtain ⟨R, hR⟩ := gradientValue_bounded a ha
  have hq (σ : Assignment a.q.N (a.nstar+1)) :
      MemLp (fun X => (gradientValue a X : ℂ)) ∞
        (a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ)) := by
    apply memLp_top_of_bound
      (Complex.measurable_ofReal.comp (gradientValue_measurable a)).aestronglyMeasurable R
    exact Filter.Eventually.of_forall fun X => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hR X
  let T := SFLean.Full.W.SDX005.diagonalMultiplier a.pathJob.geometry
    (fun X => (gradientValue a X : ℂ)) hq
  have hp : T.IsPositive := diagonalMultiplier_positive a.pathJob.geometry
    (gradientValue a) (gradientValue_measurable a) R hR (gradientValue_nonneg a) hq
  have hs : ∀ f ∈ colorSymmetric a.pathJob, T f ∈ colorSymmetric a.pathJob :=
    diagonal_preserves_symmetric a ha hq
  let G : Colored a →L[ℂ] Colored a := T.restrict hs
  refine ⟨G, ?_, ?_⟩
  · constructor
    · intro f g
      exact hp.isSymmetric f.val g.val
    · intro f
      exact hp.re_inner_nonneg_left f.val
  · intro f σ
    exact SFLean.Full.W.SDX005.l2Multiplier_formula _ _ (hq σ) (f.val σ)

end SFLean.Full.W.AMM19
