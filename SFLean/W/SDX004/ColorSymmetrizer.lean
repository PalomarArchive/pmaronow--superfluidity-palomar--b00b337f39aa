module

public import SFLean.W.SDX004.Average
public import SFLean.W.SDX004.Actions

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.SDX004
open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem originalAverage_formula (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (f : OriginalLabelled B) :
    groupAverage (originalAction B hB hperm) f =ᵐ[B.law.restrict (originalAllowed B)]
      permutationAverage f := by
  rw [groupAverage_apply]
  have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun π => originalAction B hB hperm π f)
  have ht := Lp.coeFn_smul (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹
    (∑ π, originalAction B hB hperm π f)
  have hp : ∀ᵐ x ∂B.law.restrict (originalAllowed B),
      ∀ π, originalAction B hB hperm π f x = f (reindex π x) :=
    ae_all_iff.mpr (fun π => originalAction_apply B hB hperm π f)
  filter_upwards [hs, ht, hp] with x hs ht hp
  rw [ht, Pi.smul_apply, smul_eq_mul, hs]
  simp only [permutationAverage, Fintype.card_perm, Fintype.card_fin,
    ← Complex.ofReal_natCast]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => hp π)

theorem coloredAverage_formula (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (f : ColoredLabelled B) (σ : Assignment N C) :
    groupAverage (coloredAction B hB hperm) f σ =ᵐ[B.law.restrict (colorAllowed B σ)]
      coloredPermutationAverage (fun τ y => f τ y) σ := by
  rw [groupAverage_apply, PiLp.smul_apply]
  change ⇑((Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹ •
    (WithLp.ofLp (∑ π, coloredAction B hB hperm π f)) σ) =ᵐ[_] _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hs := Lp.coeFn_fun_finsetSum Finset.univ (fun π => coloredAction B hB hperm π f σ)
  have ht := Lp.coeFn_smul (Fintype.card (Equiv.Perm (Fin N)) : ℂ)⁻¹
    (∑ π, coloredAction B hB hperm π f σ)
  have hp : ∀ᵐ x ∂B.law.restrict (colorAllowed B σ),
      ∀ π, coloredAction B hB hperm π f σ x = f (reindex π σ) (reindex π x) :=
    ae_all_iff.mpr (fun π => coloredAction_apply B hB hperm π f σ)
  filter_upwards [hs, ht, hp] with x hs ht hp
  rw [ht, Pi.smul_apply, smul_eq_mul, hs]
  simp only [coloredPermutationAverage, Fintype.card_perm, Fintype.card_fin,
    ← Complex.ofReal_natCast]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => hp π)

theorem ColorSymmetrizerStatement_holds (B : ColorGeometry X N C) :
    SFLean.Full.Thermal.Sandwich.ColorSymmetrizerStatement B := by
  intro hB hperm
  obtain ⟨hP, hPP⟩ := groupAverage_properties (originalAction B hB hperm)
    (originalAction_one B hB hperm) (originalAction_mul B hB hperm)
  obtain ⟨hQ, hQQ⟩ := groupAverage_properties (coloredAction B hB hperm)
    (coloredAction_one B hB hperm) (coloredAction_mul B hB hperm)
  exact ⟨groupAverage (originalAction B hB hperm), groupAverage (coloredAction B hB hperm),
    hP, hQ, hPP, hQQ, originalAverage_formula B hB hperm,
    coloredAverage_formula B hB hperm⟩

end SFLean.Full.W.SDX004
