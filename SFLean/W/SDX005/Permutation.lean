module

public import SFLean.Full.Thermal.Sandwich.Colors

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX005

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem originalAllowed_permute (B : ColorGeometry X N C)
    (π : Equiv.Perm (Fin N)) (x : Configuration X N) :
    (fun i => x (π i)) ∈ originalAllowed B ↔ x ∈ originalAllowed B := by
  constructor
  · rintro ⟨hr, hp⟩
    constructor
    · intro i
      simpa using hr (π.symm i)
    · intro i j hij
      simpa using hp (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  · rintro ⟨hr, hp⟩
    exact ⟨fun i => hr (π i), fun i j hij => hp (π i) (π j) (π.injective.ne hij)⟩

theorem colorAllowed_permute (B : ColorGeometry X N C)
    (π : Equiv.Perm (Fin N)) (σ : Assignment N C) (x : Configuration X N)
    (hx : x ∈ colorAllowed B σ) :
    (fun i => x (π i)) ∈ colorAllowed B (fun i => σ (π i)) := by
  rcases hx with ⟨hr, hp, hc⟩
  exact ⟨fun i hi => hr (π i) hi,
    fun i j hij hi hj => hp (π i) (π j) (π.injective.ne hij) hi hj,
    fun i n hi => hc (π i) n hi⟩

theorem colorAmplitude_permute (B : ColorGeometry X N C)
    (π : Equiv.Perm (Fin N)) (σ : Assignment N C) (x : Configuration X N) :
    colorAmplitude B (fun i => σ (π i)) (fun i => x (π i)) = colorAmplitude B σ x := by
  exact Equiv.prod_comp π (fun i => match σ i with
    | none => (1 : ℝ)
    | some n => Real.sqrt (B.weight n) * B.cutoff n (x i))

theorem totalColorLog_permute (B : ColorGeometry X N C)
    (π : Equiv.Perm (Fin N)) (x : Configuration X N) :
    totalColorLog B (fun i => x (π i)) = totalColorLog B x := by
  exact Equiv.sum_comp π (fun i => colorLog B (x i))

theorem zeroOriginal_permutationAverage (B : ColorGeometry X N C)
    (hB : MeasurableSet (originalAllowed B))
    (P : OriginalLabelled B →L[ℂ] OriginalLabelled B)
    (hP : ∀ f, ∀ᵐ x ∂B.law.restrict (originalAllowed B),
      P f x = permutationAverage f x) (f : OriginalLabelled B) :
    ∀ᵐ x ∂B.law, zeroOriginal B (P f) x =
      ((N.factorial : ℝ) : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
        zeroOriginal B f (fun i => x (π i)) := by
  classical
  filter_upwards [(ae_restrict_iff' hB).mp (hP f)] with x hx
  by_cases ho : x ∈ originalAllowed B
  · have hh (π : Equiv.Perm (Fin N)) :
        (fun i => x (π i)) ∈ originalAllowed B := (originalAllowed_permute B π x).mpr ho
    simpa [zeroOriginal, ho, hh, permutationAverage] using hx ho
  · have hh (π : Equiv.Perm (Fin N)) :
        (fun i => x (π i)) ∉ originalAllowed B := by
      simpa only [originalAllowed_permute] using ho
    simp [zeroOriginal, ho, hh]

theorem weightedColor_intertwining (B : ColorGeometry X N C)
    (hB : ColorBounds B) (hLaw : PermutationInvariantLaw B)
    (w : Assignment N C → Configuration X N → ℂ)
    (hw : ∀ π : Equiv.Perm (Fin N), ∀ σ x,
      w (fun i => σ (π i)) (fun i => x (π i)) = w σ x)
    (T : OriginalLabelled B →L[ℂ] ColoredLabelled B)
    (hT : ∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      (T f σ) x = w σ x * zeroOriginal B f x)
    (P : OriginalLabelled B →L[ℂ] OriginalLabelled B)
    (Q : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (hP : ∀ f, ∀ᵐ x ∂B.law.restrict (originalAllowed B),
      P f x = permutationAverage f x)
    (hQ : ∀ f σ, ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      (Q f σ) x = coloredPermutationAverage (fun τ y => (f τ) y) σ x) :
    Q.comp T = T.comp P := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro σ
  apply Lp.ext
  have ht (π : Equiv.Perm (Fin N)) :
      ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
        (T f (fun i => σ (π i))) (fun i => x (π i)) =
          w σ x * zeroOriginal B f (fun i => x (π i)) := by
    have hmp := (hLaw π).quasiMeasurePreserving.restrict
      (fun x hx => colorAllowed_permute B π σ x hx)
    filter_upwards [hmp.ae (hT f (fun i => σ (π i)))] with x hx
    simpa only [hw] using hx
  filter_upwards [hQ (T f) σ, hT (P f) σ, ae_all_iff.mpr ht,
    ae_restrict_of_ae (zeroOriginal_permutationAverage B hB.2.2.2.2.1 P hP f)]
    with x hq ht hp hz
  change (Q (T f) σ) x = (T (P f) σ) x
  rw [hq, ht, hz]
  simp only [coloredPermutationAverage, hp, ← Finset.mul_sum]
  ring

theorem ColorPermutationIntertwiningStatement_holds (B : ColorGeometry X N C)
    (P : OriginalLabelled B →L[ℂ] OriginalLabelled B)
    (Q : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (V : OriginalLabelled B →L[ℂ] ColoredLabelled B) :
    SFLean.Full.Thermal.Sandwich.ColorPermutationIntertwiningStatement B P Q V := by
  intro hB hLaw hV hP hQ
  exact weightedColor_intertwining B hB hLaw
    (fun σ x => (colorAmplitude B σ x : ℂ))
    (fun π σ x => congrArg Complex.ofReal (colorAmplitude_permute B π σ x))
    V hV P Q hP hQ

theorem NormalizedColorPermutationStatement_holds (B : ColorGeometry X N C)
    (P : OriginalLabelled B →L[ℂ] OriginalLabelled B)
    (Q : ColoredLabelled B →L[ℂ] ColoredLabelled B)
    (U : OriginalLabelled B →ₗᵢ[ℂ] ColoredLabelled B) :
    SFLean.Full.Thermal.Sandwich.NormalizedColorPermutationStatement B P Q U := by
  intro hB hLaw hU hP hQ
  apply weightedColor_intertwining B hB hLaw
    (fun σ x => ((Real.exp (-totalColorLog B x) * colorAmplitude B σ x : ℝ) : ℂ))
    _ U.toContinuousLinearMap hU P Q hP hQ
  intro π σ x
  rw [totalColorLog_permute, colorAmplitude_permute]

end SFLean.Full.W.SDX005
