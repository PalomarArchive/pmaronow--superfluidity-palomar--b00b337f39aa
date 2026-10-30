module

public import SFLean.Full.Contrib.ACAL.Profiles
public import SFLean.W.THW025.RetainedMarginal
public import SFLean.W.THW039.Algebra
public import SFLean.W.THW008.Coordinates

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL27

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem tail_quasiMeasurePreserving (g : Geometry) (j : ℕ) :
    Measure.QuasiMeasurePreserving (Fin.tail : Config (j+1) → Config j)
      (configLaw g (j+1)) (configLaw g j) := by
  let := SFLean.Full.W.THW008.pointLaw_sigmaFinite g
  let := SFLean.Full.W.THW008.configLaw_sigmaFinite g j
  have h := (Measure.quasiMeasurePreserving_snd
    (μ := pointLaw g) (ν := configLaw g j)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) => pointLaw g) 0).quasiMeasurePreserving
  convert h using 1
  · funext X i
    simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
  · rfl

theorem normalizedOrbital_ne_zero {g : Geometry} {j : ℕ} {r : ℝ} {w : Orbital}
    {X : Config j} {y : Point} (h : normalizedOrbital g r w X y ≠ 0) :
    w.value y ≠ 0 := by
  intro hy
  simp [normalizedOrbital, rawOrbital, hy] at h

theorem insertion_support {g : Geometry} {j : ℕ} {r : ℝ} {w : Orbital}
    {u : Jet g j} {v : Jet g (j+1)} {S : Set Point}
    (hw : tsupport w.value ⊆ S) (hrel : insertionRelation r w u v)
    (hu : ∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → ∀ i, X i ∈ S) :
    ∀ᵐ Y ∂configLaw g (j+1), v.1 Y ≠ 0 → ∀ i, Y i ∈ S := by
  filter_upwards [hrel, (tail_quasiMeasurePreserving g j).ae hu] with Y hY htail hv
  rw [hY] at hv
  have hold : u.1 (Fin.tail Y) ≠ 0 := left_ne_zero_of_mul hv
  have hnew : normalizedOrbital g r w (Fin.tail Y) (Y 0) ≠ 0 := by
    exact_mod_cast right_ne_zero_of_mul hv
  intro i
  refine Fin.cases ?_ (fun q => ?_) i
  · exact hw (subset_tsupport _ (normalizedOrbital_ne_zero hnew))
  · exact htail hold q

theorem rms_support {g : Geometry} {j : ℕ} {u v : Jet g j} {S : Set Point}
    (hu : ∀ᵐ X ∂configLaw g j, u.1 X ≠ 0 → ∀ i, X i ∈ S)
    (hv : ∀ᵐ X ∂configLaw g j, ‖v.1 X‖^2 =
      (Nat.factorial j : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin j), ‖u.1 (fun i => X (π i))‖^2) :
    ∀ᵐ X ∂configLaw g j, v.1 X ≠ 0 → ∀ i, X i ∈ S := by
  classical
  have hp : ∀ᵐ X ∂configLaw g j, ∀ π : Equiv.Perm (Fin j),
      u.1 (fun i => X (π i)) ≠ 0 → ∀ i, X (π i) ∈ S :=
    ae_all_iff.mpr fun π =>
      (SFLean.Full.W.THW039.measurePreserving_permuteConfig g π).quasiMeasurePreserving.ae hu
  filter_upwards [hv, hp] with X hX hperm hne i
  by_contra hi
  have hz : ∀ π : Equiv.Perm (Fin j), u.1 (fun q => X (π q)) = 0 := by
    intro π
    by_contra hπ
    have := hperm π hπ (π.symm i)
    exact hi (by simpa using this)
  have hvzero : ‖v.1 X‖^2 = 0 := by simpa [hz] using hX
  exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hvzero))

end SFLean.Full.W.ACAL27
