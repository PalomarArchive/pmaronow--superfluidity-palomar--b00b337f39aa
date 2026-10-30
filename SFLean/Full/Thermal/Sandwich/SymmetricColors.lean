module

public import SFLean.Full.Thermal.Sandwich.Easy

@[expose] public section

/-! Finite color construction and its restriction to the actual symmetric ranges. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

def SymmetricFiniteColorConstructionStatement (B : ColorGeometry X N C) : Prop :=
  ColorBounds B → PermutationInvariantLaw B →
    ∃ (V : OriginalLabelled B →L[ℂ] ColoredLabelled B)
      (A : ColoredLabelled B →L[ℂ] ColoredLabelled B)
      (U : OriginalLabelled B →ₗᵢ[ℂ] ColoredLabelled B)
      (P : OriginalLabelled B →L[ℂ] OriginalLabelled B)
      (Q : ColoredLabelled B →L[ℂ] ColoredLabelled B),
      ColorMapFormula B V ∧ ColorMultiplierFormula B A ∧ NormalizedColorFormula B U ∧
      A.IsSymmetric ∧ V = (multiplier A 1).comp U.toContinuousLinearMap ∧
      P.IsSymmetric ∧ Q.IsSymmetric ∧ P * P = P ∧ Q * Q = Q ∧
      Q.comp V = V.comp P ∧
      Q.comp U.toContinuousLinearMap = U.toContinuousLinearMap.comp P ∧ Q * A = A * Q

theorem symmetricFiniteColorConstruction (B : ColorGeometry X N C)
    (hmap : LabelledColorMapStatement B) (hnorm : ColorNormalizationOperatorStatement B)
    (hexp : ExponentialColorMultiplierStatement B) (hiso : NormalizedColorIsometryStatement B)
    (hsym : ColorSymmetrizerStatement B)
    (hV : ∀ P Q V, ColorPermutationIntertwiningStatement B P Q V)
    (hU : ∀ P Q U, NormalizedColorPermutationStatement B P Q U)
    (hA : ∀ Q A, ColorMultiplierCommutationStatement B Q A) :
    SymmetricFiniteColorConstructionStatement B := by
  intro hB hinvariant
  obtain ⟨V, A, U, hVf, hAf, hAs, hUf, hnormalize⟩ :=
    finiteColorConstruction B hmap hnorm hexp (squaredColorNorm B) hiso hB
  obtain ⟨P, Q, hP, hQ, hPP, hQQ, hPf, hQf⟩ := hsym hB hinvariant
  exact ⟨V, A, U, P, Q, hVf, hAf, hUf, hAs, hnormalize, hP, hQ, hPP, hQQ,
    hV P Q V hB hinvariant hVf hPf hQf, hU P Q U hB hinvariant hUf hPf hQf,
    hA Q A hB hinvariant hAf hQf⟩

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace H] in
theorem restrictNormalizedColor (B : ColorGeometry X N C)
    (i : H →ₗᵢ[ℂ] OriginalLabelled B) (j : F →ₗᵢ[ℂ] ColoredLabelled B)
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B)
    (A : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (U : OriginalLabelled B →ₗᵢ[ℂ] ColoredLabelled B)
    (P : OriginalLabelled B →L[ℂ] OriginalLabelled B)
    (Q : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (hi : Set.range i = {f | P f = f}) (hj : Set.range j = {f | Q f = f})
    (hA : A.IsSymmetric) (hV : V = (multiplier A 1).comp U.toContinuousLinearMap)
    (hU : Q.comp U.toContinuousLinearMap = U.toContinuousLinearMap.comp P)
    (hQA : Q * A = A * Q)
    (hrestrict : SymmetricColorRestrictionStatement i j V U A) :
    ∃ (v : H →L[ℂ] F) (u : H →ₗᵢ[ℂ] F) (a : F →L[ℂ] F),
      a.IsSymmetric ∧ j.toContinuousLinearMap.comp v = V.comp i.toContinuousLinearMap ∧
      j.toContinuousLinearMap.comp u.toContinuousLinearMap =
        U.toContinuousLinearMap.comp i.toContinuousLinearMap ∧
      j.toContinuousLinearMap.comp a = A.comp j.toContinuousLinearMap ∧
      v = (multiplier a 1).comp u.toContinuousLinearMap := by
  apply hrestrict hA hV
  · intro f
    rw [hj]
    have hif : P (i f) = i f := by
      have h : i f ∈ Set.range i := ⟨f, rfl⟩
      rwa [hi] at h
    have he := congrArg (fun T : OriginalLabelled B →L[ℂ] ColoredLabelled B => T (i f)) hU
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      hif, Set.mem_ofPred_eq] using he
  · intro f
    rw [hj]
    have hjf : Q (j f) = j f := by
      have h : j f ∈ Set.range j := ⟨f, rfl⟩
      rwa [hj] at h
    have he := congrArg (fun T : ColoredLabelled B →L[ℂ] ColoredLabelled B => T (j f)) hQA
    simpa only [mul_apply_eq_comp, hjf, Set.mem_ofPred_eq] using he

end SFLean.Full.Thermal.Sandwich
