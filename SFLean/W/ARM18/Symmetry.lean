module

public import SFLean.W.ARM18.Measure

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM18

open SFLean.Full.Thermal.Energy

theorem rawOrbital_permute {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (π : Equiv.Perm (Fin j)) (X : Config j) (y : Point) :
    rawOrbital g r w (fun i => X (π i)) y = rawOrbital g r w X y := by
  have he : Set.range (fun i : Fin j => insertionCutoff r (distance g y (X (π i)))) =
      Set.range (fun i : Fin j => insertionCutoff r (distance g y (X i))) := by
    ext t
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨π i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨π.symm i, by simp⟩
  simp only [rawOrbital, he]

theorem fiberMass_permute {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (π : Equiv.Perm (Fin j)) (X : Config j) :
    fiberMass g r w (fun i => X (π i)) = fiberMass g r w X := by
  simp only [fiberMass, rawOrbital_permute]

theorem normalizedOrbital_permute {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (π : Equiv.Perm (Fin j)) (X : Config j) (y : Point) :
    normalizedOrbital g r w (fun i => X (π i)) y = normalizedOrbital g r w X y := by
  simp only [normalizedOrbital, rawOrbital_permute, fiberMass_permute]

def extendPermutation {j : ℕ} (π : Equiv.Perm (Fin j)) : Equiv.Perm (Fin (j+1)) where
  toFun := Fin.cases 0 (fun i => (π i).succ)
  invFun := Fin.cases 0 (fun i => (π.symm i).succ)
  left_inv i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · simp
  right_inv i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · simp

theorem permute_extend {j : ℕ} (π : Equiv.Perm (Fin j)) (Y : Config (j+1)) :
    SFLean.Full.W.THW039.permuteConfig (extendPermutation π) Y =
      Fin.cons (Y 0) (fun i => Fin.tail Y (π i)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem tail_quasiPreserving (L : OAI.HardSphere.Length) (j : ℕ) :
    Measure.QuasiMeasurePreserving (Fin.tail : Config (j+1) → Config j)
      (configLaw (.torus L) (j+1)) (configLaw (.torus L) j) := by
  letI := torusPointFinite L
  letI := torusConfigFinite L j
  have h : Measure.QuasiMeasurePreserving
      (Prod.fst ∘ (insertionEquiv j).symm)
      (configLaw (.torus L) (j+1)) (configLaw (.torus L) j) :=
    Measure.quasiMeasurePreserving_fst.comp
      (insertion_preserving L j).symm.quasiMeasurePreserving
  convert h using 1
  funext Y
  simpa only [insertionEquiv_apply, Fin.tail_cons, Function.comp_apply] using
    (congrArg Fin.tail ((insertionEquiv j).apply_symm_apply Y)).symm

theorem insertion_old_symmetry {L : OAI.HardSphere.Length} {j : ℕ} {r : ℝ}
    {w : Orbital} {u : Jet (.torus L) j} {v : Jet (.torus L) (j+1)}
    (hv : insertionRelation r w u v)
    (hu : ∀ π : Equiv.Perm (Fin j),
      (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw (.torus L) j] u.1) :
    ∀ π : Equiv.Perm (Fin j),
      (fun Y => v.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i))))
        =ᵐ[configLaw (.torus L) (j+1)] v.1 := by
  intro π
  have hp := (SFLean.Full.W.THW039.measurePreserving_permuteConfig
    (.torus L) (extendPermutation π)).quasiMeasurePreserving.ae hv
  have ht := (tail_quasiPreserving L j).ae (hu π)
  filter_upwards [hp, ht, hv] with Y hpY htY hvY
  rw [permute_extend] at hpY
  simp only [Fin.tail_cons, Fin.cons_zero, normalizedOrbital_permute] at hpY
  exact hpY.trans (by rw [htY]; exact hvY.symm)

end SFLean.Full.W.ARM18
