module

public import SFLean.W.AMM17.Symmetric
public import SFLean.Full.Thermal.Sandwich.SymmetricColors
public import SFLean.W.SDX002.ColorMap
public import SFLean.W.SDX003.NormalizedIsometry
public import SFLean.W.SDX005.Exponential
public import SFLean.W.SDX005.Normalization
public import SFLean.W.SDX005.Permutation
public import SFLean.W.SDX006.ColorMultiplier
public import SFLean.W.SDX040.SymmetricColorRestriction

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.AMM17
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.AMM
open SFLean.Full.W.SDX004

theorem ColorMapsStatement_holds : SFLean.Full.Contrib.AMM.ColorMapsStatement := by
  intro a ha
  have hB := geometry_colorBounds a.pathJob ha.2.2
  have hperm := geometry_permutationInvariant a.pathJob
  obtain ⟨V, A, U, hV, hAf, hAs, hU, hnormalize⟩ :=
    finiteColorConstruction a.pathJob.geometry
      (SFLean.Full.W.SDX002.LabelledColorMapStatement_holds _)
      (SFLean.Full.W.SDX005.ColorNormalizationOperatorStatement_holds _)
      (SFLean.Full.W.SDX005.ExponentialColorMultiplierStatement_holds _)
      (squaredColorNorm _)
      (SFLean.Full.W.SDX003.NormalizedColorIsometryStatement_holds _) hB
  let P := groupAverage (originalAction a.pathJob.geometry hB hperm)
  let Q := groupAverage (coloredAction a.pathJob.geometry hB hperm)
  have hPf := originalAverage_formula a.pathJob.geometry hB hperm
  have hQf := coloredAverage_formula a.pathJob.geometry hB hperm
  have hQU : Q.comp U.toContinuousLinearMap = U.toContinuousLinearMap.comp P :=
    SFLean.Full.W.SDX005.NormalizedColorPermutationStatement_holds
      a.pathJob.geometry P Q U hB hperm hU hPf hQf
  have hQA : Q * A = A * Q :=
    SFLean.Full.W.SDX006.ColorMultiplierCommutationStatement_holds
      a.pathJob.geometry Q A hB hperm hAf hQf
  obtain ⟨v, u, b, hbs, hv, hu, hb, hn⟩ :=
    restrictNormalizedColor a.pathJob.geometry (originalInclusion a) (colorInclusion a)
      V A U P Q (originalInclusion_range a hB hperm) (colorInclusion_range a hB hperm)
      hAs hnormalize hQU hQA
      (SFLean.Full.W.SDX040.SymmetricColorRestrictionStatement_holds _ _ _ _ _)
  refine ⟨⟨V, v, u, b⟩, hV, hbs, hn, hv, ?_⟩
  intro f σ
  have he := congrArg (fun T : Colored a →L[ℂ] ColoredLabelled a.pathJob.geometry => T f) hb
  change colorInclusion a (b f) = A (colorInclusion a f) at he
  change ∀ᵐ X ∂a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ),
    (colorInclusion a (b f) σ) X =
      (totalColorLog a.pathJob.geometry X : ℂ) * (colorInclusion a f σ) X
  rw [he]
  exact hAf (colorInclusion a f) σ

end SFLean.Full.W.AMM17
