module

public import SFLean.W.CMM30.Blocks

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM30
open SFLean.Full.Contrib.CMM

def blockFiberEquiv (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (c : Option (Fin (a.nstar+1))) :
    Fin (blockSize a o c) ≃ {i : Fin a.q.N // occupationAssignment a o i = c} :=
  Equiv.ofBijective (fun j => ⟨blockEquiv a o ho ⟨c,j⟩, blockIndex_color a o ho c j⟩) (by
    constructor
    · intro i j he
      have h := (blockEquiv a o ho).injective (congrArg Subtype.val he)
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · intro i
      obtain ⟨⟨d,j⟩, hj⟩ := (blockEquiv a o ho).surjective i.val
      have hd : d = c := by
        rw [← blockIndex_color a o ho d j, hj]
        exact i.property
      subst d
      exact ⟨j, Subtype.ext hj⟩)

def blockPermutation (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N)
    (τ : ∀ c, Equiv.Perm (Fin (blockSize a o c))) : Equiv.Perm (Fin a.q.N) :=
  (blockEquiv a o ho).permCongr (Equiv.Perm.sigmaCongrRight τ)

theorem blockPermutation_apply (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N)
    (τ : ∀ c, Equiv.Perm (Fin (blockSize a o c)))
    (c : Option (Fin (a.nstar+1))) (j : Fin (blockSize a o c)) :
    blockPermutation a o ho τ (blockEquiv a o ho ⟨c,j⟩) =
      blockEquiv a o ho ⟨c,τ c j⟩ := by
  simp [blockPermutation, Equiv.permCongr_apply]

theorem blockPermutation_preserves (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N)
    (τ : ∀ c, Equiv.Perm (Fin (blockSize a o c))) (i : Fin a.q.N) :
    occupationAssignment a o (blockPermutation a o ho τ i) = occupationAssignment a o i := by
  obtain ⟨⟨c,j⟩, rfl⟩ := (blockEquiv a o ho).surjective i
  rw [blockPermutation_apply, blockIndex_color, blockIndex_color]

def preservingEquiv (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) :
    (∀ c, Equiv.Perm (Fin (blockSize a o c))) ≃
      {π : Equiv.Perm (Fin a.q.N) //
        ∀ i, occupationAssignment a o (π i) = occupationAssignment a o i} :=
  Equiv.ofBijective (fun τ => ⟨blockPermutation a o ho τ, blockPermutation_preserves a o ho τ⟩) (by
    constructor
    · intro τ υ he
      funext c
      apply Equiv.ext
      intro j
      have hj := congrArg (fun p => p.val (blockEquiv a o ho ⟨c,j⟩)) he
      simp only [blockPermutation_apply] at hj
      have hs := (blockEquiv a o ho).injective hj
      exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    · intro π
      let τ (c : Option (Fin (a.nstar+1))) :=
        (blockFiberEquiv a o ho c).symm.permCongr
          (π.val.subtypePerm (fun i => by rw [π.property i]))
      refine ⟨τ, Subtype.ext ?_⟩
      apply Equiv.ext
      intro i
      obtain ⟨⟨c,j⟩, rfl⟩ := (blockEquiv a o ho).surjective i
      rw [blockPermutation_apply]
      have he := (blockFiberEquiv a o ho c).apply_symm_apply
        ((π.val.subtypePerm (fun i => by rw [π.property i]))
          (blockFiberEquiv a o ho c j))
      exact congrArg Subtype.val he)

theorem sum_preserving (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (F : Equiv.Perm (Fin a.q.N) → ℝ≥0∞) :
    (∑ π : Equiv.Perm (Fin a.q.N),
      if (∀ i, occupationAssignment a o (π i) = occupationAssignment a o i) then F π else 0) =
      ∑ τ : ∀ c, Equiv.Perm (Fin (blockSize a o c)), F (blockPermutation a o ho τ) := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simpa [preservingEquiv, Equiv.ofBijective] using
    ((preservingEquiv a o ho).sum_comp (fun π => F π.val)).symm

theorem product_sum_permutations (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (F : ∀ c, Equiv.Perm (Fin (blockSize a o c)) → ℝ≥0∞) :
    (∑ τ : ∀ c, Equiv.Perm (Fin (blockSize a o c)), ∏ c, F c (τ c)) =
      ∏ c, ∑ π, F c π := by
  simpa using (Finset.prod_univ_sum
    (fun c => (Finset.univ : Finset (Equiv.Perm (Fin (blockSize a o c))))) F).symm

end SFLean.Full.W.CMM30
