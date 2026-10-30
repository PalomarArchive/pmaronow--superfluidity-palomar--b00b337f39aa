module

public import SFLean.Full.Contrib.CMM.Model
public import SFLean.W.AMM22.Symmetry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped BigOperators
open SFLean.Full.Thermal.Sandwich SFLean.Full.Contrib.CMM

namespace SFLean.Full.W.CMM22

theorem originalSymmetric_eq_fixed (a : Application)
    (hB : ColorBounds a.geometry) (hperm : PermutationInvariantLaw a.geometry) :
    Contrib.AMM.originalSymmetric a = AMM22.fixedSpace
      (SDX004.originalAction a.geometry hB hperm) := by
  have he : {f : OriginalLabelled a.geometry | ∀ π : Equiv.Perm (Fin a.q.N),
      ∀ᵐ X ∂a.law, f (fun i => X (π i)) = f X} =
      {f | ∀ π, SDX004.originalAction a.geometry hB hperm π f = f} := by
    ext f
    constructor
    · intro hf π
      exact Lp.ext ((SDX004.originalAction_apply _ hB hperm π f).trans (hf π))
    · intro hf π
      have hh := SDX004.originalAction_apply _ hB hperm π f
      rw [hf π] at hh
      exact hh.symm
  change (Submodule.span ℂ _).topologicalClosure = _
  rw [he, AMM22.closure_span_fixed]

theorem colorSymmetric_eq_fixed (a : Application)
    (hB : ColorBounds a.geometry) (hperm : PermutationInvariantLaw a.geometry) :
    Contrib.AMM.colorSymmetric a = AMM22.fixedSpace
      (SDX004.coloredAction a.geometry hB hperm) := by
  have he : {f : ColoredLabelled a.geometry | ∀ (π : Equiv.Perm (Fin a.q.N)) σ,
      ∀ᵐ X ∂a.geometry.law.restrict (colorAllowed a.geometry σ),
        (f (fun i => σ (π i))) (fun i => X (π i)) = (f σ) X} =
      {f | ∀ π, SDX004.coloredAction a.geometry hB hperm π f = f} := by
    ext f
    constructor
    · intro hf π
      apply PiLp.ext
      intro σ
      exact Lp.ext ((SDX004.coloredAction_apply _ hB hperm π f σ).trans (hf π σ))
    · intro hf π σ
      have hh := SDX004.coloredAction_apply _ hB hperm π f σ
      rw [hf π] at hh
      exact hh.symm
  change (Submodule.span ℂ _).topologicalClosure = _
  rw [he, AMM22.closure_span_fixed]

theorem original_average_eq (a : Application) (hB : ColorBounds a.geometry)
    (hperm : PermutationInvariantLaw a.geometry) :
    SDX004.groupAverage (SDX004.originalAction a.geometry hB hperm) =
      (originalInclusion a).toContinuousLinearMap.comp
        (originalInclusion a).toContinuousLinearMap.adjoint := by
  apply AMM22.average_eq_projection _ (SDX004.originalAction_one _ hB hperm)
    (SDX004.originalAction_mul _ hB hperm)
  change (Set.range (Subtype.val : Original a → _)) = _
  rw [Subtype.range_coe_subtype]
  exact congrArg (fun S : Submodule ℂ (OriginalLabelled a.geometry) =>
    (S : Set (OriginalLabelled a.geometry))) (originalSymmetric_eq_fixed a hB hperm)

theorem color_average_eq (a : Application) (hB : ColorBounds a.geometry)
    (hperm : PermutationInvariantLaw a.geometry) :
    SDX004.groupAverage (SDX004.coloredAction a.geometry hB hperm) =
      (colorInclusion a).toContinuousLinearMap.comp
        (colorInclusion a).toContinuousLinearMap.adjoint := by
  apply AMM22.average_eq_projection _ (SDX004.coloredAction_one _ hB hperm)
    (SDX004.coloredAction_mul _ hB hperm)
  change (Set.range (Subtype.val : Colored a → _)) = _
  rw [Subtype.range_coe_subtype]
  exact congrArg (fun S : Submodule ℂ (ColoredLabelled a.geometry) =>
    (S : Set (ColoredLabelled a.geometry))) (colorSymmetric_eq_fixed a hB hperm)

/-- The full labelled color map intertwines the fixed orthogonal projections. -/
theorem colorMap_projection (a : Application) (M : ColorMaps a) (hM : MapsLinked a M)
    (hB : ColorBounds a.geometry) (hperm : PermutationInvariantLaw a.geometry) :
    ((colorInclusion a).toContinuousLinearMap.comp
      (colorInclusion a).toContinuousLinearMap.adjoint).comp M.labelled =
      M.labelled.comp ((originalInclusion a).toContinuousLinearMap.comp
        (originalInclusion a).toContinuousLinearMap.adjoint) := by
  rw [← original_average_eq a hB hperm, ← color_average_eq a hB hperm]
  exact SDX005.ColorPermutationIntertwiningStatement_holds _ _ _ _ hB hperm hM.1
    (SDX004.originalAverage_formula _ hB hperm)
    (SDX004.coloredAverage_formula _ hB hperm)

end SFLean.Full.W.CMM22
