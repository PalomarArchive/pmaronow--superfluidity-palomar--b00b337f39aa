module

/- Adapted from the proved AMM17 symmetric helpers. -/
public import SFLean.W.AMM18.Geometry
public import SFLean.W.SDX004.ColorSymmetrizer
public import SFLean.Full.Contrib.AMM18.Projection

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.AMM18
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.AMM
open SFLean.Full.W.SDX004

section Average
variable {G E : Type*} [Fintype G] [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem average_fixed_iff (R : G → E →ₗᵢ[ℂ] E)
    (hmul : ∀ g h f, R g (R h f) = R (g * h) f) (f : E) :
    groupAverage R f = f ↔ ∀ g, R g f = f := by
  classical
  constructor
  · intro hf g
    rw [← hf]
    simp only [groupAverage_apply, map_smul, map_sum, hmul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  · intro hf
    rw [groupAverage_apply]
    simp only [hf, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast Fintype.card_ne_zero

theorem invariant_closure (R : G → E →ₗᵢ[ℂ] E)
    (hmul : ∀ g h f, R g (R h f) = R (g * h) f) :
    (Submodule.span ℂ {f | ∀ g, R g f = f}).topologicalClosure =
      (groupAverage R).eqLocus (ContinuousLinearMap.id ℂ E) := by
  have he : {f | ∀ g, R g f = f} =
      ((groupAverage R).eqLocus (ContinuousLinearMap.id ℂ E) : Set E) := by
    ext f
    exact (average_fixed_iff R hmul f).symm
  rw [he, Submodule.span_eq]
  exact (ContinuousLinearMap.isClosed_eqLocus _ _).submodule_topologicalClosure_eq

end Average

theorem original_invariant_iff (P : SFLean.Full.Fix2.SAND.PathJob)
    (hB : ColorBounds P.geometry) (hperm : PermutationInvariantLaw P.geometry)
    (f : OriginalLabelled P.geometry) :
    (∀ π : Equiv.Perm (Fin P.q.N), ∀ᵐ X ∂P.law,
      f (fun i => X (π i)) = f X) ↔ ∀ π, originalAction P.geometry hB hperm π f = f := by
  constructor
  · intro hf π
    exact Lp.ext ((originalAction_apply _ _ _ π f).trans (hf π))
  · intro hf π
    filter_upwards [originalAction_apply P.geometry hB hperm π f] with X hX
    rw [hf π] at hX
    exact hX.symm

theorem color_invariant_iff (P : SFLean.Full.Fix2.SAND.PathJob)
    (hB : ColorBounds P.geometry) (hperm : PermutationInvariantLaw P.geometry)
    (f : ColoredLabelled P.geometry) :
    (∀ π : Equiv.Perm (Fin P.q.N), ∀ σ,
      ∀ᵐ X ∂P.geometry.law.restrict (colorAllowed P.geometry σ),
      (f (fun i => σ (π i))) (fun i => X (π i)) = (f σ) X) ↔
      ∀ π, coloredAction P.geometry hB hperm π f = f := by
  constructor
  · intro hf π
    apply PiLp.ext
    intro σ
    exact Lp.ext ((coloredAction_apply _ _ _ π f σ).trans (hf π σ))
  · intro hf π σ
    filter_upwards [coloredAction_apply P.geometry hB hperm π f σ] with X hX
    rw [hf π] at hX
    exact hX.symm

theorem originalSymmetric_eq (P : SFLean.Full.Fix2.SAND.PathJob)
    (hB : ColorBounds P.geometry) (hperm : PermutationInvariantLaw P.geometry) :
    originalSymmetric P =
      (groupAverage (originalAction P.geometry hB hperm)).eqLocus
        (ContinuousLinearMap.id ℂ (OriginalLabelled P.geometry)) := by
  have he : {f : OriginalLabelled P.geometry | ∀ π : Equiv.Perm (Fin P.q.N),
      ∀ᵐ X ∂P.law, f (fun i => X (π i)) = f X} =
      {f | ∀ π, originalAction P.geometry hB hperm π f = f} := by
    ext f
    exact original_invariant_iff P hB hperm f
  change (Submodule.span ℂ _).topologicalClosure = _
  rw [he]
  exact invariant_closure _ (originalAction_mul _ _ _)

theorem colorSymmetric_eq (P : SFLean.Full.Fix2.SAND.PathJob)
    (hB : ColorBounds P.geometry) (hperm : PermutationInvariantLaw P.geometry) :
    colorSymmetric P =
      (groupAverage (coloredAction P.geometry hB hperm)).eqLocus
        (ContinuousLinearMap.id ℂ (ColoredLabelled P.geometry)) := by
  have he : {f : ColoredLabelled P.geometry | ∀ π : Equiv.Perm (Fin P.q.N), ∀ σ,
      ∀ᵐ X ∂P.geometry.law.restrict (colorAllowed P.geometry σ),
      (f (fun i => σ (π i))) (fun i => X (π i)) = (f σ) X} =
      {f | ∀ π, coloredAction P.geometry hB hperm π f = f} := by
    ext f
    exact color_invariant_iff P hB hperm f
  change (Submodule.span ℂ _).topologicalClosure = _
  rw [he]
  exact invariant_closure _ (coloredAction_mul _ _ _)

theorem originalInclusion_range (a : Application)
    (hB : ColorBounds a.pathJob.geometry) (hperm : PermutationInvariantLaw a.pathJob.geometry) :
    Set.range (originalInclusion a) =
      {f | groupAverage (originalAction a.pathJob.geometry hB hperm) f = f} := by
  have hm (f : OriginalLabelled a.pathJob.geometry) :
      f ∈ originalSymmetric a.pathJob ↔
      groupAverage (originalAction a.pathJob.geometry hB hperm) f = f := by
    rw [originalSymmetric_eq _ hB hperm]
    rfl
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact (hm _).mp g.property
  · intro hf
    exact ⟨⟨f, (hm _).mpr hf⟩, rfl⟩

theorem colorInclusion_range (a : Application)
    (hB : ColorBounds a.pathJob.geometry) (hperm : PermutationInvariantLaw a.pathJob.geometry) :
    Set.range (colorInclusion a) =
      {f | groupAverage (coloredAction a.pathJob.geometry hB hperm) f = f} := by
  have hm (f : ColoredLabelled a.pathJob.geometry) :
      f ∈ colorSymmetric a.pathJob ↔
      groupAverage (coloredAction a.pathJob.geometry hB hperm) f = f := by
    rw [colorSymmetric_eq _ hB hperm]
    rfl
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact (hm _).mp g.property
  · intro hf
    exact ⟨⟨f, (hm _).mpr hf⟩, rfl⟩

theorem projection_eq_of_fixed_range {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (i : H →ₗᵢ[ℂ] F) (Q : F →L[ℂ] F) (hQ : Q.IsSymmetric) (hQQ : Q * Q = Q)
    (hrange : Set.range i = {f | Q f = f}) :
    i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint = Q := by
  let P := i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint
  have hid (f : H) : i.toContinuousLinearMap.adjoint (i f) = f :=
    congrArg (fun T : H →L[ℂ] H => T f) i.adjoint_comp_self
  have hfix (f : H) : Q (i f) = i f := by
    have hf : i f ∈ Set.range i := ⟨f, rfl⟩
    rwa [hrange] at hf
  have hQP : Q.comp P = P := by ext f; exact hfix _
  have hPQ : P.comp Q = Q := by
    ext f
    have hfixed : Q f ∈ Set.range i := by
      rw [hrange]
      exact congrArg (fun T : F →L[ℂ] F => T f) hQQ
    obtain ⟨g, hg⟩ := hfixed
    rw [ContinuousLinearMap.comp_apply, ← hg]
    change i (i.toContinuousLinearMap.adjoint (i g)) = i g
    rw [hid]
  have hPadj : P.adjoint = P := by
    dsimp [P]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have he := congrArg ContinuousLinearMap.adjoint hQP
  rw [ContinuousLinearMap.adjoint_comp, hQ.clm_adjoint_eq, hPadj] at he
  exact he.symm.trans hPQ

theorem colorProjection_eq_average (a : Application)
    (hB : ColorBounds a.pathJob.geometry) (hperm : PermutationInvariantLaw a.pathJob.geometry) :
    Contrib.AMM18.colorProjection a =
      groupAverage (coloredAction a.pathJob.geometry hB hperm) := by
  obtain ⟨hQ, hQQ⟩ := groupAverage_properties (coloredAction a.pathJob.geometry hB hperm)
    (coloredAction_one _ _ _) (coloredAction_mul _ _ _)
  exact projection_eq_of_fixed_range (colorInclusion a) _ hQ hQQ
    (colorInclusion_range a hB hperm)

end SFLean.Full.W.AMM18
