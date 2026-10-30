module

public import SFLean.Full.Thermal.Sandwich.Colors
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX006

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem totalColorLog_permute (B : ColorGeometry X N C)
    (π : Equiv.Perm (Fin N)) (x : Configuration X N) :
    totalColorLog B (fun i => x (π i)) = totalColorLog B x := by
  exact Equiv.sum_comp π (fun i => colorLog B (x i))

theorem colorAllowed_permute (B : ColorGeometry X N C)
    (π : Equiv.Perm (Fin N)) (σ : Assignment N C) (x : Configuration X N) :
    (fun i => x (π i)) ∈ colorAllowed B (fun i => σ (π i)) ↔
      x ∈ colorAllowed B σ := by
  constructor
  · rintro ⟨h₀, hp, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simpa using h₀ (π.symm i) (by simpa using hi)
    · intro i j hij hi hj
      simpa using hp (π.symm i) (π.symm j)
        (fun h => hij (π.symm.injective h)) (by simpa using hi) (by simpa using hj)
    · intro i n hi
      simpa using hc (π.symm i) n (by simpa using hi)
  · rintro ⟨h₀, hp, hc⟩
    exact ⟨fun i hi => h₀ (π i) hi,
      fun i j hij hi hj => hp (π i) (π j) (fun h => hij (π.injective h)) hi hj,
      fun i n hi => hc (π i) n hi⟩

theorem colorRestricted_permutation (B : ColorGeometry X N C)
    (hB : ColorBounds B) (hμ : PermutationInvariantLaw B)
    (π : Equiv.Perm (Fin N)) (σ : Assignment N C) :
    MeasurePreserving (fun x : Configuration X N => fun i => x (π i))
      (B.law.restrict (colorAllowed B σ))
      (B.law.restrict (colorAllowed B (fun i => σ (π i)))) := by
  have hs : (fun x : Configuration X N => fun i => x (π i)) ⁻¹'
      colorAllowed B (fun i => σ (π i)) = colorAllowed B σ := by
    ext x
    exact colorAllowed_permute B π σ x
  simpa only [hs] using
    (hμ π).restrict_preimage (hB.2.2.2.2.2 (fun i => σ (π i)))

theorem ColorMultiplierCommutationStatement_holds (B : ColorGeometry X N C)
    (Q A : ColoredLabelled B →L[ℂ] ColoredLabelled B) :
    SFLean.Full.Thermal.Sandwich.ColorMultiplierCommutationStatement B Q A := by
  intro hB hμ hA hQ
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro σ
  apply Lp.ext
  have hperm (π : Equiv.Perm (Fin N)) :
      ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
        (A f (fun i => σ (π i))) (fun i => x (π i)) =
          (totalColorLog B x : ℂ) * (f (fun i => σ (π i))) (fun i => x (π i)) := by
    filter_upwards [(colorRestricted_permutation B hB hμ π σ).quasiMeasurePreserving.ae
      (hA f (fun i => σ (π i)))] with x hx
    simpa only [totalColorLog_permute] using hx
  filter_upwards [hQ (A f) σ, hA (Q f) σ, hQ f σ, ae_all_iff.mpr hperm]
    with x hQA hAQ hQf hp
  change (Q (A f) σ) x = (A (Q f) σ) x
  rw [hQA, hAQ, hQf]
  unfold coloredPermutationAverage
  calc
    _ = ((N.factorial : ℝ) : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin N), (totalColorLog B x : ℂ) *
          (f (fun i => σ (π i))) (fun i => x (π i)) := by
      congr 1
      exact Finset.sum_congr rfl (fun π _ => hp π)
    _ = _ := by rw [← Finset.mul_sum]; ring

end SFLean.Full.W.SDX006
