module

public import SFLean.Full.Operators.Fix.Reuse.OPW062.Pair

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Operators.Fix.Reuse.OPW062

section Abstract
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem solve_positive_pair (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ x y, B x y = star (B y x)) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hl : ∀ x, δ * ‖x‖ ^ 2 ≤ (B x x).re)
    (hu : ∀ x, (B x x).re ≤ M * ‖x‖ ^ 2) (j : E →L[ℂ] F) :
    ∃ S : F →L[ℂ] E, ∀ f v, B v (S f) = inner ℂ (j v) f := by
  have hp : ∀ x, 0 ≤ (B x x).re := fun x =>
    (mul_nonneg hδ.le (sq_nonneg _)).trans (hl x)
  let Bc := B.mkContinuous₂ M (sesq_bound_of_diagonal B hs hp hM hu)
  let T := InnerProductSpace.continuousLinearMapOfBilin Bc
  have hrep (x y : E) : inner ℂ (T x) y = B x y :=
    InnerProductSpace.continuousLinearMapOfBilin_apply Bc x y
  have hright (x y : E) : inner ℂ x (T y) = B x y := by
    rw [← inner_conj_symm, hrep]
    exact (hs x y).symm
  have hunit : IsUnit T :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map T
      (c := ⟨δ, hδ.le⟩) (by exact hδ) (fun x => by
        change ‖x‖ ^ 2 * δ ≤ ‖inner ℂ (T x) x‖
        rw [hrep]
        apply le_trans ?_ (Complex.re_le_norm _)
        simpa only [mul_comm] using hl x)
  obtain ⟨t, ht⟩ := hunit
  let e : E ≃L[ℂ] E := ContinuousLinearEquiv.ofUnit t
  have he (x : E) : T (e.symm x) = x := by
    rw [← ht]
    exact e.apply_symm_apply x
  let S : F →L[ℂ] E := e.symm.toContinuousLinearMap.comp j.adjoint
  refine ⟨S, fun f v => ?_⟩
  rw [← hright, show T (S f) = j.adjoint f from he (j.adjoint f)]
  exact j.adjoint_inner_right v f

omit [CompleteSpace E] [CompleteSpace F] in
theorem pair_resolvent_properties (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ x y, B x y = star (B y x))
    (hp : ∀ x, 0 ≤ (B x x).re) (j : E →L[ℂ] F) (S : F →L[ℂ] E)
    (hS : ∀ f v, B v (S f) = inner ℂ (j v) f)
    (hj : Function.Injective j) (hd : DenseRange j) :
    (j.comp S).IsSymmetric ∧ Function.Injective (j.comp S) ∧
      ∀ f, 0 ≤ (inner ℂ f ((j.comp S) f)).re := by
  have he (f g : F) : inner ℂ (j (S f)) g = inner ℂ f (j (S g)) := by
    rw [← hS g (S f), hs, hS f (S g)]
    exact inner_conj_symm _ _
  refine ⟨he, ?_, ?_⟩
  · apply (j.comp S).ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro f hf
    have hz : S f = 0 := hj (by simpa using hf)
    have horth (v : E) : inner ℂ (j v) f = 0 := by
      rw [← hS f v, hz, map_zero]
    have hall : ∀ v : F, inner ℂ v f = 0 := by
      intro v
      exact hd.induction_on v (isClosed_eq (by fun_prop) continuous_const) horth
    exact inner_self_eq_zero.mp (hall f)
  · intro f
    change 0 ≤ (inner ℂ f (j (S f))).re
    rw [← he f f, ← hS f (S f)]
    exact hp (S f)

end Abstract
end SFLean.Full.Operators.Fix.Reuse.OPW062
