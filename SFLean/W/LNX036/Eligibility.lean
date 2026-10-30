module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section

open scoped Classical

namespace SFLean.Full.W.LNX036

open SFLean.Full.NCRI.Local

theorem eligible_of_mem_listChoices (p : Parameters) (s : SlabSample p)
    (v : ActiveCell p) (L : LabelList p) (hL : L ∈ listChoices p s v)
    (i : Row p) (hi : i ∈ L.entries) : eligible p s i := by
  unfold listChoices at hL
  split_ifs at hL with hcard
  · simp only [List.mem_toFinset, List.mem_map] at hL
    obtain ⟨l, hl, rfl⟩ := hL
    have hmem : i ∈ (eligibleRows p s v.val).toList :=
      (List.perm_of_mem_permutations hl).mem_iff.mp (List.mem_of_mem_take hi)
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2.2
  · have hnil : L = ⟨[]⟩ := Finset.mem_singleton.mp hL
    simp [hnil] at hi

theorem eligible_of_retained (p : Parameters) (w : Marked p)
    (hw : selected p w) (i : Row p) (hi : i ∈ retained p w.2) :
    eligible p w.1 i := by
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hi
  exact eligible_of_mem_listChoices p w.1 v (w.2 v) (hw.2.2 v) i
    (List.mem_toFinset.mp hv)

theorem pathOf_reconstruct (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (z : Row p → SFLean.Full.NCRI.Path) (i : Row p) :
    pathOf p (reconstruct p E π z).1 i = z i := by
  ext t
  rfl

theorem matching_on_frozen (p : Parameters) (w : Marked p)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p w) π)
    (i : Row p) (hi : i ∉ retained p w.2) : π i = w.1.2.1.val i := by
  apply hπ i (w.1.2.1.val i) (pathOf p w.1 i)
  simp [expose, hi]

theorem frozenPath_expose (p : Parameters) (w : Marked p) (i : Row p)
    (hi : i ∉ retained p w.2) :
    frozenPath p (expose p w) i = pathOf p w.1 i := by
  simp [frozenPath, expose, hi]

theorem RetainedEligibilityStatement_holds :
    SFLean.Full.NCRI.Local.RetainedEligibilityStatement := by
  intro p _ E hE π hπ z hz _ i hi
  obtain ⟨w, hw, rfl⟩ := hE
  have hir : i ∈ retained p w.2 := hi
  let σ : Equiv.Perm (Row p) := Equiv.ofBijective _ w.1.2.1.property
  let k : Row p := σ.symm (π i)
  have hki : w.1.2.1.val k = π i := σ.apply_symm_apply (π i)
  have hk : k ∈ retained p w.2 := by
    by_contra hnot
    have hπk := matching_on_frozen p w π hπ k hnot
    have heq : k = i := π.injective (hπk.trans hki)
    exact hnot (heq.symm ▸ hir)
  have hei := eligible_of_retained p w hw i hir
  have hek := eligible_of_retained p w hw k hk
  refine ⟨hei.1, ?_, ?_, ?_⟩
  · change ∀ j, j ≠ π i → _ < dist (w.1.1.2 (π i)) (w.1.1.2 j)
    simpa only [hki] using hek.2.1
  · rw [pathOf_reconstruct]
    exact (hz i hi).1
  · rw [pathOf_reconstruct]
    exact (hz i hi).2.1

theorem FrozenEligibilityStatement_holds :
    SFLean.Full.NCRI.Local.FrozenEligibilityStatement := by
  intro p _ w _ π hπ z hz i hi
  have hir : i ∉ retained p w.2 := hi
  have hmatch := matching_on_frozen p w π hπ i hir
  have hzi : z i = pathOf p w.1 i :=
    (hz i hi).trans (frozenPath_expose p w i hir)
  unfold eligible
  rw [pathOf_reconstruct, hzi]
  change
    ((∀ k, k ≠ i → _ < dist (w.1.1.1 i) (w.1.1.1 k)) ∧
      (∀ j, j ≠ π i → _ < dist (w.1.1.2 (π i)) (w.1.1.2 j)) ∧
      halfMinus p (w.1.1.1 i) (pathOf p w.1 i) ∧
      halfPlus p (w.1.1.2 (π i)) (pathOf p w.1 i)) ↔ _
  rw [hmatch]

end SFLean.Full.W.LNX036
