module

public import SFLean.Full.Contrib.AMM.Model
public import SFLean.W.SDX004.ColorSymmetrizer
public import SFLean.W.SDX005.Permutation

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped BigOperators
open SFLean.Full.Thermal.Sandwich SFLean.Full.Contrib.AMM

namespace SFLean.Full.W.AMM22

variable {E H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def fixedSpace (R : G → E →ₗᵢ[ℂ] E) : Submodule ℂ E :=
  ⨅ g, LinearMap.ker ((R g).toLinearMap - LinearMap.id)

theorem mem_fixedSpace (R : G → E →ₗᵢ[ℂ] E) (f : E) :
    f ∈ fixedSpace R ↔ ∀ g, R g f = f := by
  simp [fixedSpace, sub_eq_zero]

theorem fixedSpace_closed (R : G → E →ₗᵢ[ℂ] E) :
    IsClosed (fixedSpace R : Set E) := by
  have he : (fixedSpace R : Set E) = ⋂ g, {f | R g f = f} := by
    ext f
    simp [mem_fixedSpace]
  rw [he]
  exact isClosed_iInter (fun g => isClosed_eq (R g).continuous continuous_id)

theorem closure_span_fixed (R : G → E →ₗᵢ[ℂ] E) :
    (Submodule.span ℂ {f | ∀ g, R g f = f}).topologicalClosure = fixedSpace R := by
  have he : {f : E | ∀ g, R g f = f} = (fixedSpace R : Set E) := by
    ext f
    exact (mem_fixedSpace R f).symm
  rw [he, Submodule.span_eq, (fixedSpace_closed R).submodule_topologicalClosure_eq]

theorem average_eq_projection [Fintype G] [Group G] [CompleteSpace E]
    (R : G → E →ₗᵢ[ℂ] E) (h1 : ∀ f, R 1 f = f)
    (hmul : ∀ g h f, R g (R h f) = R (g*h) f)
    (i : H →ₗᵢ[ℂ] E) (hrange : Set.range i = (fixedSpace R : Set E)) :
    SFLean.Full.W.SDX004.groupAverage R =
      i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint := by
  let Q := SFLean.Full.W.SDX004.groupAverage R
  have hs : Q.IsSymmetric :=
    (SFLean.Full.W.SDX004.groupAverage_properties R h1 hmul).1
  have hQ (g : G) (f : E) : R g (Q f) = Q f := by
    simp only [Q, SFLean.Full.W.SDX004.groupAverage_apply, map_smul, map_sum, hmul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have hi (f : H) : Q (i f) = i f := by
    have hf : i f ∈ (fixedSpace R : Set E) := by
      rw [← hrange]
      exact ⟨f, rfl⟩
    have hh := (mem_fixedSpace R (i f)).mp hf
    simp only [Q, SFLean.Full.W.SDX004.groupAverage_apply, hh,
      Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast Fintype.card_ne_zero
  ext x
  obtain ⟨y, hy⟩ : Q x ∈ Set.range i := by
    rw [hrange]
    exact (mem_fixedSpace R _).mpr (fun g => hQ g x)
  have ha : i.toContinuousLinearMap.adjoint x = y := by
    apply ext_inner_left ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right, ← i.inner_map_map z y, hy]
    have hh := hs (i z) x
    change inner ℂ (Q (i z)) x = inner ℂ (i z) (Q x) at hh
    rw [hi] at hh
    exact hh
  change Q x = i (i.toContinuousLinearMap.adjoint x)
  rw [ha, hy]

theorem originalSymmetric_eq_fixed (a : Application)
    (hB : ColorBounds a.pathJob.geometry)
    (hperm : PermutationInvariantLaw a.pathJob.geometry) :
    originalSymmetric a.pathJob = fixedSpace
      (SFLean.Full.W.SDX004.originalAction a.pathJob.geometry hB hperm) := by
  have he : {f : OriginalLabelled a.pathJob.geometry | ∀ π : Equiv.Perm (Fin a.pathJob.q.N),
      ∀ᵐ X ∂a.pathJob.law, f (fun i => X (π i)) = f X} =
      {f | ∀ π, SFLean.Full.W.SDX004.originalAction a.pathJob.geometry hB hperm π f = f} := by
    ext f
    constructor
    · intro hf π
      apply Lp.ext
      exact (SFLean.Full.W.SDX004.originalAction_apply _ hB hperm π f).trans (hf π)
    · intro hf π
      have hh := SFLean.Full.W.SDX004.originalAction_apply _ hB hperm π f
      rw [hf π] at hh
      exact hh.symm
  change (Submodule.span ℂ _).topologicalClosure = _
  rw [he, closure_span_fixed]

theorem colorSymmetric_eq_fixed (a : Application)
    (hB : ColorBounds a.pathJob.geometry)
    (hperm : PermutationInvariantLaw a.pathJob.geometry) :
    colorSymmetric a.pathJob = fixedSpace
      (SFLean.Full.W.SDX004.coloredAction a.pathJob.geometry hB hperm) := by
  have he : {f : ColoredLabelled a.pathJob.geometry | ∀ (π : Equiv.Perm (Fin a.pathJob.q.N)) σ,
      ∀ᵐ X ∂a.pathJob.geometry.law.restrict (colorAllowed a.pathJob.geometry σ),
        (f (fun i => σ (π i))) (fun i => X (π i)) = (f σ) X} =
      {f | ∀ π, SFLean.Full.W.SDX004.coloredAction a.pathJob.geometry hB hperm π f = f} := by
    ext f
    constructor
    · intro hf π
      apply PiLp.ext
      intro σ
      apply Lp.ext
      exact (SFLean.Full.W.SDX004.coloredAction_apply _ hB hperm π f σ).trans (hf π σ)
    · intro hf π σ
      have hh := SFLean.Full.W.SDX004.coloredAction_apply _ hB hperm π f σ
      rw [hf π] at hh
      exact hh.symm
  change (Submodule.span ℂ _).topologicalClosure = _
  rw [he, closure_span_fixed]

theorem original_average_eq (a : Application) (hB : ColorBounds a.pathJob.geometry)
    (hperm : PermutationInvariantLaw a.pathJob.geometry) :
    SFLean.Full.W.SDX004.groupAverage
      (SFLean.Full.W.SDX004.originalAction a.pathJob.geometry hB hperm) =
      (originalInclusion a).toContinuousLinearMap.comp
        (originalInclusion a).toContinuousLinearMap.adjoint := by
  apply average_eq_projection _ (SFLean.Full.W.SDX004.originalAction_one _ hB hperm)
    (SFLean.Full.W.SDX004.originalAction_mul _ hB hperm)
  change (Set.range (Subtype.val : Original a → _)) = _
  rw [Subtype.range_coe_subtype]
  exact congrArg (fun S : Submodule ℂ (OriginalLabelled a.pathJob.geometry) =>
    (S : Set (OriginalLabelled a.pathJob.geometry))) (originalSymmetric_eq_fixed a hB hperm)

theorem color_average_eq (a : Application) (hB : ColorBounds a.pathJob.geometry)
    (hperm : PermutationInvariantLaw a.pathJob.geometry) :
    SFLean.Full.W.SDX004.groupAverage
      (SFLean.Full.W.SDX004.coloredAction a.pathJob.geometry hB hperm) =
      (colorInclusion a).toContinuousLinearMap.comp
        (colorInclusion a).toContinuousLinearMap.adjoint := by
  apply average_eq_projection _ (SFLean.Full.W.SDX004.coloredAction_one _ hB hperm)
    (SFLean.Full.W.SDX004.coloredAction_mul _ hB hperm)
  change (Set.range (Subtype.val : Colored a → _)) = _
  rw [Subtype.range_coe_subtype]
  exact congrArg (fun S : Submodule ℂ (ColoredLabelled a.pathJob.geometry) =>
    (S : Set (ColoredLabelled a.pathJob.geometry))) (colorSymmetric_eq_fixed a hB hperm)

/-- Both canonical orthogonal projections intertwine the full labelled color map. -/
theorem colorMap_projection (a : Application) (M : ColorMaps a) (hM : MapsLinked a M)
    (hB : ColorBounds a.pathJob.geometry)
    (hperm : PermutationInvariantLaw a.pathJob.geometry) :
    ((colorInclusion a).toContinuousLinearMap.comp
      (colorInclusion a).toContinuousLinearMap.adjoint).comp M.labelled =
      M.labelled.comp ((originalInclusion a).toContinuousLinearMap.comp
        (originalInclusion a).toContinuousLinearMap.adjoint) := by
  rw [← original_average_eq a hB hperm, ← color_average_eq a hB hperm]
  exact SFLean.Full.W.SDX005.ColorPermutationIntertwiningStatement_holds
    _ _ _ _ hB hperm hM.1
    (SFLean.Full.W.SDX004.originalAverage_formula _ hB hperm)
    (SFLean.Full.W.SDX004.coloredAverage_formula _ hB hperm)

end SFLean.Full.W.AMM22
