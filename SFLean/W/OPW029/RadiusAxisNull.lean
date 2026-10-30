module

public import SFLean.Full.Operators.GibbsNodes
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open SFLean.Full.Operators
open scoped BigOperators

namespace SFLean.Full.W.OPW029

theorem exists_cross_ne_zero (n : R3) (hn : n ≠ 0) :
    ∃ v : R3, cross3 n v ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := congrArg (fun v : R3 => v 0)
    (h (WithLp.toLp 2 ![0, 0, 1]))
  have h1 := congrArg (fun v : R3 => v 1)
    (h (WithLp.toLp 2 ![0, 0, 1]))
  have h2 := congrArg (fun v : R3 => v 0)
    (h (WithLp.toLp 2 ![0, 1, 0]))
  simp [cross3, cross_apply] at h0 h1 h2
  apply hn
  ext c
  fin_cases c <;> simp_all

theorem linear_fiber_null {N : ℕ} {F : Ambient N →ₗ[ℝ] (Fin 3 → ℝ)}
    (hF : F ≠ 0) (z : Fin 3 → ℝ) :
    ambientLaw N {X | F X = z} = 0 := by
  let S : AffineSubspace ℝ (Ambient N) :=
    (affineSpan ℝ ({z} : Set (Fin 3 → ℝ))).comap F.toAffineMap
  have hS : S ≠ ⊤ := by
    intro h
    have he (X : Ambient N) : F X = z := by
      have hX : X ∈ S := by rw [h]; trivial
      exact (AffineSubspace.mem_affineSpan_singleton ℝ (Fin 3 → ℝ)).mp hX
    have hz : z = 0 := by simpa using (he 0).symm
    apply hF
    ext X c
    exact congrFun ((he X).trans hz) c
  have : Measure.IsAddHaarMeasure (ambientLaw N) := by
    unfold ambientLaw
    infer_instance
  have hcoe : (S : Set (Ambient N)) = {X | F X = z} := by
    ext X
    simp [S]
  rw [← hcoe]
  exact Measure.addHaar_affineSubspace (ambientLaw N) S hS

def particleCrossLinear {N : ℕ} (n : R3) (j : Fin N) :
    Ambient N →ₗ[ℝ] (Fin 3 → ℝ) :=
  (crossProduct n).comp
    ({ toFun := fun X c => X (j, c)
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : Ambient N →ₗ[ℝ] (Fin 3 → ℝ))

theorem particle_axis_null {N : ℕ} (n center : R3) (j : Fin N) (hn : n ≠ 0) :
    ambientLaw N {X | cross3 n (position X j - center) = 0} = 0 := by
  obtain ⟨v, hv⟩ := exists_cross_ne_zero n hn
  have hF : particleCrossLinear n j ≠ 0 := by
    intro h
    have hz := LinearMap.congr_fun h (WithLp.toLp 2 (fun p : Direction N => v p.2))
    apply hv
    ext c
    exact congrFun hz c
  have hset : {X | cross3 n (position X j - center) = 0} =
      {X | particleCrossLinear n j X = crossProduct n center} := by
    ext X
    change WithLp.toLp 2 (crossProduct n (fun c => (position X j - center) c)) = 0 ↔ _
    rw [WithLp.toLp_eq_zero]
    change crossProduct n ((fun c => X (j, c)) - (fun c => center c)) = 0 ↔ _
    rw [map_sub, sub_eq_zero]
    rfl
  rw [hset]
  exact linear_fiber_null hF _

theorem radiusSquared_pos_ae (N : ℕ) (hN : 0 < N) (n center : R3) (hn : n ≠ 0) :
    ∀ᵐ X ∂ambientLaw N, 0 < radiusSquared n center X := by
  let j : Fin N := ⟨0, hN⟩
  have hne : ∀ᵐ X ∂ambientLaw N, cross3 n (position X j - center) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using particle_axis_null n center j hn
  filter_upwards [hne] with X hX
  unfold radiusSquared
  apply Finset.sum_pos'
  · intro i hi
    exact sq_nonneg _
  · exact ⟨j, Finset.mem_univ j, pow_pos (norm_pos_iff.mpr hX) 2⟩

theorem RadiusAxisNullStatement_holds : SFLean.Full.Operators.RadiusAxisNullStatement := by
  intro N hN U a n center hn
  have hn0 : n ≠ 0 := by
    intro h
    simp [h] at hn
  filter_upwards [radiusSquared_pos_ae N hN n center hn0] with X hX
  intro hphysical
  simpa [radiusObservable, hphysical] using hX

end SFLean.Full.W.OPW029
