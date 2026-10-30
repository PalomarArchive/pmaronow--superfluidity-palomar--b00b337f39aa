module

public import SFLean.Full.Cycles.ProductNodes

@[expose] public section

noncomputable section
namespace SFLean.Full.W.CYW012
open SFLean.Full.Cycles

theorem cycleLabels_rotate (ho : OrbitEnumerationStatement) {N : ℕ}
    (π : Equiv.Perm (Fin N)) (i : Fin N) (j : Fin (cycleLength π i)) :
    cycleLabels π i (finRotate (cycleLength π i) j) = π (cycleLabels π i j) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (cycle_length_pos π i).ne'
  have hlast : (π ^ (n + 1)) i = i := by
    simpa [hn] using (ho N π i).2.2
  unfold cycleLabels
  revert j
  rw [hn]
  intro j
  by_cases hj : j.val < n
  · rcases j with ⟨j, hjn⟩
    rw [finRotate_of_lt hj]
    simp [pow_succ', Equiv.Perm.mul_apply]
  · have he : j = Fin.last n := Fin.ext (by dsimp; omega)
    rw [he, finRotate_last]
    simpa [pow_succ', Equiv.Perm.mul_apply] using hlast.symm

theorem complementLabels_permutation {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N)
    (j : Fin (N - cycleLength π i)) :
    (complementLabels π i (complementPermutation π i j)).val =
      π (complementLabels π i j).val := by
  simp [complementPermutation, Equiv.Perm.subtypePerm_apply]

theorem CycleSplitLabelsStatement_holds : CycleSplitLabelsStatement := by
  classical
  intro ho N π i
  let f : Fin (cycleLength π i) ⊕ Fin (N - cycleLength π i) → Fin N :=
    Sum.elim (cycleLabels π i) (fun j => (complementLabels π i j).val)
  have hmem (j : Fin (cycleLength π i)) : cycleLabels π i j ∈ orbit π i :=
    (ho N π i).2.1 _ |>.mpr ⟨j, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl ((ho N π i).1 hab)
        | inr b =>
          change cycleLabels π i a = (complementLabels π i b).val at hab
          have hb := (complementLabels π i b).property
          exact False.elim ((Finset.mem_compl.mp hb) (hab ▸ hmem a))
      | inr a =>
        cases b with
        | inl b =>
          change (complementLabels π i a).val = cycleLabels π i b at hab
          have ha := (complementLabels π i a).property
          exact False.elim ((Finset.mem_compl.mp ha) (hab.symm ▸ hmem b))
        | inr b =>
          exact congrArg Sum.inr ((complementLabels π i).injective (Subtype.ext hab))
    · intro j
      by_cases hj : j ∈ orbit π i
      · obtain ⟨k, hk⟩ := (ho N π i).2.1 j |>.mp hj
        exact ⟨.inl k, hk⟩
      · let j' : ↥(orbit π i)ᶜ := ⟨j, Finset.mem_compl.mpr hj⟩
        exact ⟨.inr ((complementLabels π i).symm j'),
          congrArg Subtype.val ((complementLabels π i).apply_symm_apply j')⟩
  let e : SplitLabels N (cycleLength π i) (N - cycleLength π i) :=
    (Equiv.ofBijective f hf).symm
  refine ⟨e, (fun _ => rfl), (fun _ => rfl), ?_⟩
  intro j
  apply e.symm.injective
  rw [e.symm_apply_apply]
  obtain ⟨a, rfl⟩ := e.symm.surjective j
  rw [e.apply_symm_apply]
  cases a with
  | inl a => exact (cycleLabels_rotate ho π i a).symm
  | inr a => exact (complementLabels_permutation π i a).symm

end SFLean.Full.W.CYW012
