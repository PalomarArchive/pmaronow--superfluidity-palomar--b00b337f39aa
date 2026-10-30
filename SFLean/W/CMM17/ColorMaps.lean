module

public import SFLean.Full.Contrib.CMM.OperatorLeaves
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

namespace SFLean.Full.W.CMM17
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.CMM
open SFLean.Full.W.SDX004

theorem originalInclusion_range (a : Application)
    (hB : ColorBounds a.geometry) (hperm : PermutationInvariantLaw a.geometry) :
    Set.range (originalInclusion a) =
      {f | groupAverage (originalAction a.geometry hB hperm) f = f} := by
  have hm (f : OriginalLabelled a.geometry) :
      f ∈ SFLean.Full.Contrib.AMM.originalSymmetric a ↔
      groupAverage (originalAction a.geometry hB hperm) f = f := by
    rw [SFLean.Full.W.AMM17.originalSymmetric_eq a hB hperm]
    rfl
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact (hm _).mp g.property
  · intro hf
    exact ⟨⟨f, (hm _).mpr hf⟩, rfl⟩

theorem colorInclusion_range (a : Application)
    (hB : ColorBounds a.geometry) (hperm : PermutationInvariantLaw a.geometry) :
    Set.range (colorInclusion a) =
      {f | groupAverage (coloredAction a.geometry hB hperm) f = f} := by
  have hm (f : ColoredLabelled a.geometry) :
      f ∈ SFLean.Full.Contrib.AMM.colorSymmetric a ↔
      groupAverage (coloredAction a.geometry hB hperm) f = f := by
    rw [SFLean.Full.W.AMM17.colorSymmetric_eq a hB hperm]
    rfl
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact (hm _).mp g.property
  · intro hf
    exact ⟨⟨f, (hm _).mpr hf⟩, rfl⟩

/-- The fixed native symmetric carriers inherit the finite color construction. -/
theorem ColorMapsStatement_holds : SFLean.Full.Contrib.CMM.ColorMapsStatement := by
  intro a ha
  have hB := SFLean.Full.W.AMM17.geometry_colorBounds a ha
  have hperm := SFLean.Full.W.AMM17.geometry_permutationInvariant a
  obtain ⟨V, A, U, hV, hAf, hAs, hU, hnormalize⟩ :=
    finiteColorConstruction a.geometry
      (SFLean.Full.W.SDX002.LabelledColorMapStatement_holds _)
      (SFLean.Full.W.SDX005.ColorNormalizationOperatorStatement_holds _)
      (SFLean.Full.W.SDX005.ExponentialColorMultiplierStatement_holds _)
      (squaredColorNorm _)
      (SFLean.Full.W.SDX003.NormalizedColorIsometryStatement_holds _) hB
  let P := groupAverage (originalAction a.geometry hB hperm)
  let Q := groupAverage (coloredAction a.geometry hB hperm)
  have hPf := originalAverage_formula a.geometry hB hperm
  have hQf := coloredAverage_formula a.geometry hB hperm
  have hQU : Q.comp U.toContinuousLinearMap = U.toContinuousLinearMap.comp P :=
    SFLean.Full.W.SDX005.NormalizedColorPermutationStatement_holds
      a.geometry P Q U hB hperm hU hPf hQf
  have hQA : Q * A = A * Q :=
    SFLean.Full.W.SDX006.ColorMultiplierCommutationStatement_holds
      a.geometry Q A hB hperm hAf hQf
  obtain ⟨v, u, b, hbs, hv, _hu, hb, hn⟩ :=
    restrictNormalizedColor a.geometry (originalInclusion a) (colorInclusion a)
      V A U P Q (originalInclusion_range a hB hperm) (colorInclusion_range a hB hperm)
      hAs hnormalize hQU hQA
      (SFLean.Full.W.SDX040.SymmetricColorRestrictionStatement_holds _ _ _ _ _)
  refine ⟨⟨V, v, u, b⟩, hV, hbs, hn, hv, ?_⟩
  intro f σ
  have he := congrArg (fun T : Colored a →L[ℂ] ColoredLabelled a.geometry => T f) hb
  change colorInclusion a (b f) = A (colorInclusion a f) at he
  change ∀ᵐ X ∂a.geometry.law.restrict (colorAllowed a.geometry σ),
    (colorInclusion a (b f) σ) X =
      (totalColorLog a.geometry X : ℂ) * (colorInclusion a f σ) X
  rw [he]
  exact hAf (colorInclusion a f) σ

end SFLean.Full.W.CMM17
