module

public import SFLean.Full.Torus.Exposure

@[expose] public section

namespace SFLean.Full.W.LTX014

open SFLean.Full.Torus
open scoped Classical

/-- Every entry of an allowed cell list is an eligible row. -/
theorem listChoice_entry_eligible (p : SlabParams) (s : SlabSample p)
    (v : Cell p) (L : LabelList p) (hL : L ∈ listChoices p s v)
    (i : Row p) (hi : i ∈ L.entries) : eligible p s i := by
  classical
  unfold listChoices at hL
  split_ifs at hL with hn
  · obtain ⟨xs, hxs, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
    subst L
    have hx : i ∈ xs := List.mem_of_mem_take hi
    have he : i ∈ (eligibleRows p s v).toList :=
      (List.mem_permutations.mp hxs).mem_iff.mp hx
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2.2
  · have hEq := Finset.mem_singleton.mp hL
    subst L
    simp at hi

/-- Selection retains only rows that are eligible in the original sample. -/
theorem selected_retained_eligible (p : SlabParams) (z : Marked p)
    (hz : selected p z) (i : Row p) (hi : i ∈ retained p z.2) :
    eligible p z.1 i := by
  classical
  obtain ⟨v, _, hiv⟩ := Finset.mem_biUnion.mp hi
  exact listChoice_entry_eligible p z.1 v (z.2 v) (hz.2 v) i
    (List.mem_toFinset.mp hiv)

/-- The exposed slot of every unretained row is fixed by a matching. -/
theorem matchesFrozen_eq_on_complement (p : SlabParams) (z : Marked p)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p z) π)
    (k : Row p) (hk : k ∉ retained p z.2) : π k = z.1.2.1.val k := by
  apply hπ k (z.1.2.1.val k) (pathOf p z.1 k)
  simp only [expose, ite_eq_right hk]

/-- A retained row is matched to an original retained slot. -/
theorem matching_retained_slot_preimage (p : SlabParams) (z : Marked p)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p z) π)
    (i : Row p) (hi : i ∈ retained p z.2) :
    ∃ k ∈ retained p z.2, z.1.2.1.val k = π i := by
  classical
  obtain ⟨k, hk⟩ := z.1.2.1.property.2 (π i)
  refine ⟨k, ?_, hk⟩
  by_contra hn
  have hmatch := matchesFrozen_eq_on_complement p z π hπ k hn
  have hki : k = i := π.injective (hmatch.trans hk)
  exact hn (hki.symm ▸ hi)

/-- The retained-row eligibility step of `prop:slab-law`, P:3535–3601. -/
theorem RetainedEligibilityInvariantStatement_holds :
    SFLean.Full.Torus.RetainedEligibilityInvariantStatement := by
  intro p _ E hE π hπ ω hω _ i hi
  obtain ⟨z, hz, rfl⟩ := hE
  have hret : i ∈ retained p z.2 := hi
  have he := selected_retained_eligible p z hz i hret
  obtain ⟨k, hk, hslot⟩ := matching_retained_slot_preimage p z π hπ i hret
  have hek := selected_retained_eligible p z hz k hk
  have hper := hω i hi
  refine ⟨he.1, ?_, hper.1, hper.2.1⟩
  change ∀ l, l ≠ π i → s0 p <
    SFLean.Full.Defs.Paths.torusDistance (side p) (z.1.1.2 (π i)) (z.1.1.2 l)
  simpa only [hslot] using hek.2.1

end SFLean.Full.W.LTX014
