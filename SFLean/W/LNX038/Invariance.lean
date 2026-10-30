module

public import SFLean.W.LNX038.Coordinates

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX038

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem listChoice_subset (p : Parameters) (s : SlabSample p) (v : ActiveCell p)
    (L : LabelList p) (hL : L ∈ listChoices p s v) {i : Row p}
    (hi : i ∈ L.entries) : i ∈ eligibleRows p s v.val := by
  unfold listChoices at hL
  split_ifs at hL
  · obtain ⟨l, hl, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
    subst L
    have hm : i ∈ l := List.mem_of_mem_take hi
    exact Finset.mem_toList.mp ((List.mem_permutations.mp hl).mem_iff.mp hm)
  · have he := Finset.mem_singleton.mp hL
    subst L
    exact False.elim (List.not_mem_nil hi)

theorem retained_eligible (p : Parameters) (w : Marked p) (hw : selected p w)
    (i : Row p) (hi : i ∈ retained p w.2) : eligible p w.1 i := by
  obtain ⟨v, _, hiv⟩ := Finset.mem_biUnion.mp hi
  have he := listChoice_subset p w.1 v (w.2 v) (hw.2.2 v) (List.mem_toFinset.mp hiv)
  exact (Finset.mem_filter.mp he).2.2

theorem matchesFrozen_maps_rows (p : Parameters) (w : Marked p)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p w) π)
    (i : Row p) (hi : i ∈ retained p w.2) : π i ∈ slots p (expose p w) := by
  obtain ⟨k, hk⟩ := w.1.2.1.property.2 (π i)
  rw [← hk, slot_expose_iff]
  by_contra hki
  have hfix := (matchesFrozen_expose_iff p w π).mp hπ k hki
  have hik : i = k := π.injective ((hk.symm).trans hfix.symm)
  exact hki (hik ▸ hi)

theorem retained_reconstruct_eligible (p : Parameters) (w : Marked p)
    (hw : selected p w) (π : Equiv.Perm (Row p))
    (hπ : matchesFrozen p (expose p w) π) (z : Row p → Path)
    (hz : ∀ i ∈ retained p w.2, z i ∈ permitted p (expose p w) i (π i))
    (i : Row p) (hi : i ∈ retained p w.2) :
    eligible p (reconstruct p (expose p w) π z).1 i := by
  have hs := matchesFrozen_maps_rows p w π hπ i hi
  obtain ⟨k, hk⟩ := w.1.2.1.property.2 (π i)
  have hki : k ∈ retained p w.2 := (slot_expose_iff p w k).mp (hk ▸ hs)
  have hkE := retained_eligible p w hw k hki
  have hEnd : ∀ j, j ≠ π i → closeScale p.spatial (D p) <
      dist (w.1.1.2 (π i)) (w.1.1.2 j) := by
    simpa only [hk] using hkE.2.1
  exact ⟨(retained_eligible p w hw i hi).1, hEnd, (hz i hi).1, (hz i hi).2.1⟩

theorem frozen_reconstruct_eligible (p : Parameters) (w : Marked p)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p w) π)
    (z : Row p → Path)
    (hz : ∀ i ∉ retained p w.2, z i = frozenPath p (expose p w) i)
    (i : Row p) (hi : i ∉ retained p w.2) :
    eligible p (reconstruct p (expose p w) π z).1 i ↔ eligible p w.1 i := by
  have hfix := (matchesFrozen_expose_iff p w π).mp hπ i hi
  have hzi : z i = pathOf p w.1 i := (hz i hi).trans (frozenPath_expose p w i hi)
  change ((∀ k, k ≠ i → closeScale p.spatial (D p) < dist (w.1.1.1 i) (w.1.1.1 k)) ∧
    (∀ j, j ≠ π i → closeScale p.spatial (D p) <
      dist (w.1.1.2 (π i)) (w.1.1.2 j)) ∧
    halfMinus p (w.1.1.1 i) (z i) ∧ halfPlus p (w.1.1.2 (π i)) (z i)) ↔ _
  rw [hfix, hzi]
  rfl

theorem reconstructed_eligibility (p : Parameters) (w : Marked p) (hw : selected p w)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p w) π)
    (z : Row p → Path)
    (hr : ∀ i ∈ retained p w.2, z i ∈ permitted p (expose p w) i (π i))
    (hf : ∀ i ∉ retained p w.2, z i = frozenPath p (expose p w) i)
    (i : Row p) :
    eligible p (reconstruct p (expose p w) π z).1 i ↔ eligible p w.1 i := by
  by_cases hi : i ∈ retained p w.2
  · exact iff_of_true (retained_reconstruct_eligible p w hw π hπ z hr i hi)
      (retained_eligible p w hw i hi)
  · exact frozen_reconstruct_eligible p w π hπ z hf i hi

theorem allocation_invariance (p : Parameters) (w : Marked p) (hw : selected p w)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p w) π)
    (z : Row p → Path)
    (hr : ∀ i ∈ retained p w.2, z i ∈ permitted p (expose p w) i (π i))
    (hf : ∀ i ∉ retained p w.2, z i = frozenPath p (expose p w) i)
    (v : ActiveCell p) :
    listChoices p (reconstruct p (expose p w) π z).1 v = listChoices p w.1 v := by
  have he : eligibleRows p (reconstruct p (expose p w) π z).1 v.val =
      eligibleRows p w.1 v.val := by
    ext i
    simp only [eligibleRows, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => reconstructed_eligibility p w hw π hπ z hr hf i
  unfold listChoices
  rw [he]

theorem allocation_invariance_holds : AllocationInvarianceStatement := by
  intro p _ w hw π hπ z hr hf v
  exact allocation_invariance p w hw π hπ z hr hf v

theorem allocationLaw_invariance (p : Parameters) (w : Marked p) (hw : selected p w)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p w) π)
    (z : Row p → Path)
    (hr : ∀ i ∈ retained p w.2, z i ∈ permitted p (expose p w) i (π i))
    (hf : ∀ i ∉ retained p w.2, z i = frozenPath p (expose p w) i) :
    allocationLaw p (reconstruct p (expose p w) π z).1 = allocationLaw p w.1 := by
  unfold allocationLaw
  congr 1
  funext v
  unfold listLaw
  rw [allocation_invariance p w hw π hπ z hr hf v]

theorem expose_reconstruct (p : Parameters) (w : Marked p) (hw : selected p w)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p w) π)
    (z : Row p → Path)
    (hr : ∀ i ∈ retained p w.2, z i ∈ permitted p (expose p w) i (π i))
    (hf : ∀ i ∉ retained p w.2, z i = frozenPath p (expose p w) i) :
    expose p (reconstruct p (expose p w) π z) = expose p w := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    change decide (eligible p (reconstruct p (expose p w) π z).1 i) =
      decide (eligible p w.1 i)
    simp only [reconstructed_eligibility p w hw π hπ z hr hf i]
  · apply Prod.ext
    · rfl
    funext i
    by_cases hi : i ∈ retained p w.2
    · change (if i ∈ retained p w.2 then Sum.inl () else Sum.inr (π i, z i)) = _
      simp only [if_pos hi, expose, if_pos hi]
    · have hfix := (matchesFrozen_expose_iff p w π).mp hπ i hi
      have hzi : z i = pathOf p w.1 i := (hf i hi).trans (frozenPath_expose p w i hi)
      change (if i ∈ retained p w.2 then Sum.inl () else Sum.inr (π i, z i)) = _
      simp only [if_neg hi, frozen_expose p w i hi, hfix, hzi]

theorem retained_eligibility_holds : RetainedEligibilityStatement := by
  intro p _ E hE π hπ z hz _ i hi
  obtain ⟨w, hw, rfl⟩ := hE
  exact retained_reconstruct_eligible p w hw π hπ z hz i hi

theorem frozen_eligibility_holds : FrozenEligibilityStatement := by
  intro p _ w _ π hπ z hz i hi
  exact frozen_reconstruct_eligible p w π hπ z hz i hi

end SFLean.Full.W.LNX038
