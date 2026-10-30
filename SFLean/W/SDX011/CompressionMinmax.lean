module

public import SFLean.W.SDX011.Resolution
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.SDX011

open SFLean.Full.Thermal.Sandwich

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem CompressionMinmaxStatement_holds :
    SFLean.Full.Thermal.Sandwich.CompressionMinmaxStatement H F := by
  intro T U _hT _hK v x w y hx hy i
  by_cases hyi : y i = 0
  · simpa only [hyi] using hx.2.1 i
  have hiy : 0 < y i := lt_of_le_of_ne (hy.2.1 i) (Ne.symm hyi)
  have ho := resolution_head_orthonormal hy hiy
  let A : (Fin (i + 1) → ℂ) →ₗ[ℂ] H :=
    Fintype.linearCombination ℂ (fun j => w j)
  let B : (Fin (i + 1) → ℂ) →ₗ[ℂ] (Fin i → ℂ) :=
    LinearMap.pi fun j => (innerSL ℂ (v j)).toLinearMap.comp (U.toLinearMap.comp A)
  have hker : B.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hcz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let f : H := A c
  have hfn : f ≠ 0 := by
    intro hz
    apply hcz
    ext j
    have hh := congrArg (fun z => inner ℂ (w (j : ℕ)) z) hz
    simpa only [f, A, Fintype.linearCombination_apply, ho.inner_right_fintype,
      inner_zero_right, Pi.zero_apply] using hh
  have htail : ∀ j < i, inner ℂ (v j) (U f) = 0 := by
    intro j hj
    have hh := congrFun (show B c = 0 from hc) (⟨j, hj⟩ : Fin i)
    exact hh
  have hlower : y i * ‖f‖ ^ 2 ≤ (inner ℂ f (compression U T f)).re := by
    simpa only [f, A, Fintype.linearCombination_apply] using resolution_head_bound hy hiy c
  have hupper := resolution_tail_bound hx i (U f) htail
  have hq : inner ℂ f (compression U T f) = inner ℂ (U f) (T (U f)) := by
    exact U.toContinuousLinearMap.adjoint_inner_right f (T (U f))
  rw [hq] at hlower
  rw [U.norm_map] at hupper
  exact (mul_le_mul_iff_of_pos_right (pow_pos (norm_pos_iff.mpr hfn) 2)).mp
    (hlower.trans hupper)

end SFLean.Full.W.SDX011
