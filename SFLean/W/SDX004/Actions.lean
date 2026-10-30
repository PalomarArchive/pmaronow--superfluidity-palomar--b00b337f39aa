module

public import SFLean.Full.Thermal.Sandwich.Colors

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.SDX004
open SFLean.Full.Thermal.Sandwich

variable {X Y : Type*} [MeasurableSpace X] {N C : ℕ}

def reindex (π : Equiv.Perm (Fin N)) (x : Fin N → Y) : Fin N → Y :=
  fun i => x (π i)

@[simp] theorem reindex_one (x : Fin N → Y) : reindex 1 x = x := rfl

@[simp] theorem reindex_reindex (π ρ : Equiv.Perm (Fin N)) (x : Fin N → Y) :
    reindex ρ (reindex π x) = reindex (π * ρ) x := rfl

theorem originalAllowed_reindex (B : ColorGeometry X N C) (π : Equiv.Perm (Fin N))
    (x : Configuration X N) : reindex π x ∈ originalAllowed B ↔ x ∈ originalAllowed B := by
  constructor
  · rintro ⟨hw, hp⟩
    exact ⟨fun i => by simpa [reindex] using hw (π.symm i), fun i j hij => by
      simpa [reindex] using hp (π.symm i) (π.symm j) (π.symm.injective.ne hij)⟩
  · rintro ⟨hw, hp⟩
    exact ⟨fun i => hw (π i), fun i j hij => hp (π i) (π j) (π.injective.ne hij)⟩

theorem colorAllowed_reindex (B : ColorGeometry X N C) (π : Equiv.Perm (Fin N))
    (σ : Assignment N C) (x : Configuration X N) :
    reindex π x ∈ colorAllowed B (reindex π σ) ↔ x ∈ colorAllowed B σ := by
  constructor
  · rintro ⟨hw, hp, hc⟩
    refine ⟨fun i hi => ?_, fun i j hij hi hj => ?_, fun i n hi => ?_⟩
    · simpa [reindex] using hw (π.symm i) (by simpa [reindex] using hi)
    · simpa [reindex] using hp (π.symm i) (π.symm j) (π.symm.injective.ne hij)
        (by simpa [reindex] using hi) (by simpa [reindex] using hj)
    · simpa [reindex] using hc (π.symm i) n (by simpa [reindex] using hi)
  · rintro ⟨hw, hp, hc⟩
    exact ⟨fun i hi => hw (π i) hi,
      fun i j hij hi hj => hp (π i) (π j) (π.injective.ne hij) hi hj,
      fun i n hi => hc (π i) n hi⟩

theorem originalRestricted_preserving (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (reindex π) (B.law.restrict (originalAllowed B))
      (B.law.restrict (originalAllowed B)) := by
  have he : reindex π ⁻¹' originalAllowed B = originalAllowed B :=
    Set.ext (originalAllowed_reindex B π)
  have hp : MeasurePreserving (reindex π) B.law B.law := hperm π
  simpa only [he] using hp.restrict_preimage hB.2.2.2.2.1

theorem colorRestricted_preserving (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (π : Equiv.Perm (Fin N)) (σ : Assignment N C) :
    MeasurePreserving (reindex π) (B.law.restrict (colorAllowed B σ))
      (B.law.restrict (colorAllowed B (reindex π σ))) := by
  have he : reindex π ⁻¹' colorAllowed B (reindex π σ) = colorAllowed B σ :=
    Set.ext (colorAllowed_reindex B π σ)
  have hp : MeasurePreserving (reindex π) B.law B.law := hperm π
  simpa only [he] using hp.restrict_preimage (hB.2.2.2.2.2 (reindex π σ))

def originalAction (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (π : Equiv.Perm (Fin N)) :
    OriginalLabelled B →ₗᵢ[ℂ] OriginalLabelled B :=
  Lp.compMeasurePreservingₗᵢ ℂ (reindex π) (originalRestricted_preserving B hB hperm π)

theorem originalAction_apply (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (π : Equiv.Perm (Fin N)) (f : OriginalLabelled B) :
    originalAction B hB hperm π f =ᵐ[B.law.restrict (originalAllowed B)]
      fun x => f (reindex π x) :=
  Lp.coeFn_compMeasurePreserving f (originalRestricted_preserving B hB hperm π)

theorem originalAction_one (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (f : OriginalLabelled B) :
    originalAction B hB hperm 1 f = f := by
  change Lp.compMeasurePreserving id _ f = f
  exact Lp.compMeasurePreserving_id_apply f

theorem originalAction_mul (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (π ρ : Equiv.Perm (Fin N)) (f : OriginalLabelled B) :
    originalAction B hB hperm π (originalAction B hB hperm ρ f) =
      originalAction B hB hperm (π * ρ) f := by
  exact (Lp.compMeasurePreserving_comp_apply f
    (originalRestricted_preserving B hB hperm ρ)
    (originalRestricted_preserving B hB hperm π)).symm

def coloredAction (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (π : Equiv.Perm (Fin N)) :
    ColoredLabelled B →ₗᵢ[ℂ] ColoredLabelled B where
  toFun f := WithLp.toLp 2 (fun σ => Lp.compMeasurePreserving (reindex π)
    (colorRestricted_preserving B hB hperm π σ) (f (reindex π σ)))
  map_add' f g := by
    apply PiLp.ext
    intro σ
    exact map_add (Lp.compMeasurePreserving (reindex π)
      (colorRestricted_preserving B hB hperm π σ)) _ _
  map_smul' c f := by
    apply PiLp.ext
    intro σ
    exact (Lp.compMeasurePreservingₗ ℂ (reindex π)
      (colorRestricted_preserving B hB hperm π σ)).map_smul c _
  norm_map' f := by
    simp only [PiLp.norm_eq_of_L2]
    congr 1
    let e : Assignment N C ≃ Assignment N C :=
      { toFun := reindex π
        invFun := reindex π.symm
        left_inv := fun σ => by funext i; simp [reindex]
        right_inv := fun σ => by funext i; simp [reindex] }
    apply Fintype.sum_equiv e _ _
    intro σ
    exact congrArg (fun r : ℝ => r ^ 2) (Lp.norm_compMeasurePreserving _ _)

theorem coloredAction_apply (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (π : Equiv.Perm (Fin N)) (f : ColoredLabelled B)
    (σ : Assignment N C) :
    coloredAction B hB hperm π f σ =ᵐ[B.law.restrict (colorAllowed B σ)]
      fun x => f (reindex π σ) (reindex π x) :=
  Lp.coeFn_compMeasurePreserving (f (reindex π σ)) (colorRestricted_preserving B hB hperm π σ)

theorem coloredAction_one (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (f : ColoredLabelled B) :
    coloredAction B hB hperm 1 f = f := by
  apply PiLp.ext
  intro σ
  change Lp.compMeasurePreserving id _ (f σ) = f σ
  exact Lp.compMeasurePreserving_id_apply (f σ)

theorem coloredAction_mul (B : ColorGeometry X N C) (hB : ColorBounds B)
    (hperm : PermutationInvariantLaw B) (π ρ : Equiv.Perm (Fin N)) (f : ColoredLabelled B) :
    coloredAction B hB hperm π (coloredAction B hB hperm ρ f) =
      coloredAction B hB hperm (π * ρ) f := by
  apply PiLp.ext
  intro σ
  exact (Lp.compMeasurePreserving_comp_apply (f (reindex (π * ρ) σ))
    (colorRestricted_preserving B hB hperm ρ (reindex π σ))
    (colorRestricted_preserving B hB hperm π σ)).symm

end SFLean.Full.W.SDX004
