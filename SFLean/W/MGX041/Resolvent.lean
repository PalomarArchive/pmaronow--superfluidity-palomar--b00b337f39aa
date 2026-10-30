module

public import SFLean.Full.Magnetic.FormNodes
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.MGX041

open SFLean.Full.Magnetic
open SFLean.Full.Defs

/-- An everywhere defined function satisfying the symmetric inner-product identity is linear. -/
def linearMapOfSymmetricFunction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H → H)
    (hsym : ∀ f g, inner ℂ (T f) g = inner ℂ f (T g)) : H →ₗ[ℂ] H where
  toFun := T
  map_add' f g := by
    apply ext_inner_left ℂ
    intro v
    calc
      inner ℂ v (T (f + g)) = inner ℂ (T v) (f + g) := (hsym v _).symm
      _ = inner ℂ (T v) f + inner ℂ (T v) g := inner_add_right _ _ _
      _ = inner ℂ v (T f + T g) := by rw [inner_add_right, hsym, hsym]
  map_smul' a f := by
    apply ext_inner_left ℂ
    intro v
    calc
      inner ℂ v (T (a • f)) = inner ℂ (T v) (a • f) := (hsym v _).symm
      _ = a * inner ℂ (T v) f := inner_smul_right _ _ _
      _ = inner ℂ v (a • T f) := by rw [inner_smul_right, hsym]

/-- The chosen weak solutions define a positive continuous linear contraction. -/
theorem N14ResolventBuildStatement_holds :
    SFLean.Full.Magnetic.N14ResolventBuildStatement := by
  intro hsolve hint hsesq hcoerc p hp
  classical
  let u : Hilbert p → Jet p := fun f => (hsolve p hp f).choose
  have hu (f : Hilbert p) : WeakSolution p f (u f) := (hsolve p hp f).choose_spec.1
  obtain ⟨hHerm, _⟩ := hsesq hint p hp
  obtain ⟨_, _, hlower, _⟩ := hcoerc hint p hp
  let T : Hilbert p → Hilbert p := fun f => Operators.scalar (u f)
  have hsym (f g : Hilbert p) : inner ℂ (T f) g = inner ℂ f (T g) := by
    calc
      inner ℂ (T f) g = shiftedPair p (u f) (u g) := ((hu g).2 _ (hu f).1).symm
      _ = star (shiftedPair p (u g) (u f)) := hHerm _ (hu g).1 _ (hu f).1
      _ = star (inner ℂ (T g) f) := congrArg star ((hu f).2 _ (hu g).1)
      _ = inner ℂ f (T g) := inner_conj_symm _ _
  have henergy (f : Hilbert p) : ‖T f‖ ^ 2 ≤ (inner ℂ (T f) f).re := by
    have hk : 0 ≤ Operators.kinetic (u f) :=
      Finset.sum_nonneg (fun d _ => sq_nonneg ‖Operators.gradient (u f) d‖)
    have he := hlower (u f) (hu f).1
    rw [(hu f).2 _ (hu f).1] at he
    dsimp [T]
    linarith
  have hbound (f : Hilbert p) : ‖T f‖ ≤ ‖f‖ := by
    have he := henergy f
    have hcs := re_inner_le_norm (𝕜 := ℂ) (T f) f
    by_cases hz : ‖T f‖ = 0
    · rw [hz]
      exact norm_nonneg f
    · have hpos : 0 < ‖T f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      apply le_of_mul_le_mul_left _ hpos
      simpa only [pow_two] using he.trans hcs
  let L : Hilbert p →ₗ[ℂ] Hilbert p := linearMapOfSymmetricFunction T hsym
  let R : Hilbert p →L[ℂ] Hilbert p :=
    L.mkContinuous 1 (by
      intro f
      change ‖T f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact hbound f)
  refine ⟨R, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact hsym
  · intro f
    change 0 ≤ (inner ℂ (T f) f).re
    exact (sq_nonneg ‖T f‖).trans (henergy f)
  · apply ContinuousLinearMap.opNorm_le_bound R zero_le_one
    intro f
    change ‖T f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact hbound f
  · intro f
    exact ⟨u f, (hu f).1, rfl, (hu f).2⟩

end SFLean.Full.W.MGX041
