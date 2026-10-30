module

public import SFLean.W.RESID14.Hilbert

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID14
open SFLean.Full.Entropy SFLean.Full.Contrib.RESID14

theorem FiniteRegisterStatement_holds : FiniteRegisterStatement := by
  classical
  intro E _ _ _ _ S hS k hk B hB
  let : CompleteSpace S := hS.completeSpace_coe
  obtain ⟨F⟩ := countable_embedding E
  obtain ⟨A⟩ := register_equiv k hk
  let j₀ : Fin k := ⟨0, hk⟩
  let p := S.orthogonalProjectionOnto
  let q := Sᗮ.orthogonalProjectionOnto
  let L : E →ₗ[ℂ] RegisterSpace k :=
    { toFun := fun x => WithLp.toLp 2 (fun z : Fin k × Bool =>
        if z.2 then B z.1 (p x) else if z.1 = j₀ then F (q x) else 0)
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ⟨j, b⟩
        cases b <;> by_cases hj : j = j₀ <;> simp [hj, map_add]
      map_smul' := by
        intro z x
        apply PiLp.ext
        rintro ⟨j, b⟩
        cases b <;> by_cases hj : j = j₀ <;> simp [hj, map_smul] }
  have hL (x : E) : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    change (∑ j : Fin k, ∑ b : Bool,
      ‖if b then B j (p x) else if j = j₀ then F (q x) else 0‖ ^ 2) = _
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
    rw [Finset.sum_add_distrib]
    simp only [apply_ite, norm_zero, F.norm_map]
    norm_num only [ite_pow, zero_pow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hB]
    exact (Submodule.norm_sq_eq_add_norm_sq_projection x S).symm
  let U₀ : E →ₗᵢ[ℂ] RegisterSpace k :=
    { toLinearMap := L
      norm_map' := fun x => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hL x) }
  let U := A.toLinearIsometry.comp U₀
  let P : Fin k → Operator ℕ := fun j => A.conjStarAlgEquiv (registerProjection j)
  let I : Fin k → Hilbert (ℕ × ℕ) →ₗᵢ[ℂ] Hilbert ℕ :=
    fun j => A.toLinearIsometry.comp (finiteSingle (j, true))
  refine ⟨U, P, I, sectors_conjugate A _ (registerProjection_orthogonal k), ?_⟩
  intro j u
  have hp : p (u : E) = u := S.orthogonalProjectionOnto_mem_subspace_eq_self u
  have hq : q (u : E) = 0 :=
    Sᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal (S.le_orthogonal_orthogonal u.property)
  change A (registerProjection j (A.symm (A (U₀ (u : E))))) =
    A (finiteSingle (j, true) (B j u))
  rw [A.symm_apply_apply]
  apply congrArg A
  apply PiLp.ext
  rintro ⟨i, b⟩
  rw [registerProjection_apply]
  change (if i = j then
    (if b then B i (p (u : E)) else if i = j₀ then F (q (u : E)) else 0) else 0) =
      (Pi.single (j, true) (B j u) : (Fin k × Bool) → Hilbert (ℕ × ℕ)) (i, b)
  cases b <;> by_cases hij : i = j <;>
    simp [hp, hq, Pi.single_apply, hij]

end SFLean.Full.W.RESID14
