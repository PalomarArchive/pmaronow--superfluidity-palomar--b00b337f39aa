module

public import SFLean.Full.Torus.Exposure

@[expose] public section

/-! Reconstruction and exposure identities on selected matching fibers. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX020

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem pathOf_reconstruct (p : SlabParams) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (ω : Row p → RowPath p) :
    pathOf p (reconstruct p E π ω).1 = ω := by
  funext i
  ext t
  rfl

theorem rows_expose (p : SlabParams) (z : Marked p) :
    rows p (expose p z) = retained p z.2 := rfl

theorem frozenPath_expose (p : SlabParams) (z : Marked p) (i : Row p)
    (hi : i ∉ retained p z.2) :
    frozenPath p (expose p z) i = pathOf p z.1 i := by
  simp only [frozenPath, expose, ite_eq_right hi]

theorem matchesFrozen_expose_iff (p : SlabParams) (z : Marked p)
    (π : Equiv.Perm (Row p)) :
    matchesFrozen p (expose p z) π ↔
      ∀ i ∉ retained p z.2, π i = z.1.2.1.val i := by
  constructor
  · intro h i hi
    apply h i (z.1.2.1.val i) (pathOf p z.1 i)
    simp only [expose, ite_eq_right hi]
  · intro h i j ω hij
    by_cases hi : i ∈ retained p z.2
    · simp only [expose, ite_eq_left hi] at hij
      cases hij
    · have hpair : (z.1.2.1.val i, pathOf p z.1 i) = (j, ω) := by
        simpa only [expose, ite_eq_right hi, Sum.inr.injEq] using hij
      exact (h i hi).trans (congrArg Prod.fst hpair)

theorem original_matchesFrozen (p : SlabParams) (z : Marked p) :
    matchesFrozen p (expose p z) (Equiv.ofBijective _ z.1.2.1.property) := by
  rw [matchesFrozen_expose_iff]
  intro i hi
  rfl

theorem reconstruct_original (p : SlabParams) (z : Marked p) :
    reconstruct p (expose p z) (Equiv.ofBijective _ z.1.2.1.property)
      (pathOf p z.1) = z := by
  apply Prod.ext
  · apply Prod.ext rfl
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · ext t i
      rfl
  · rfl

theorem reconstructed_frozen_code (p : SlabParams) (z : Marked p)
    (π : Equiv.Perm (Row p)) (ω : Row p → RowPath p)
    (hπ : matchesFrozen p (expose p z) π)
    (hω : ∀ i ∉ rows p (expose p z), ω i = frozenPath p (expose p z) i)
    (i : Row p) (hi : i ∉ retained p z.2) :
    (expose p (reconstruct p (expose p z) π ω)).2.2.2 i =
      (expose p z).2.2.2 i := by
  have hπi := (matchesFrozen_expose_iff p z π).mp hπ i hi
  have hωi := hω i hi
  rw [frozenPath_expose p z i hi] at hωi
  change (if i ∈ retained p z.2 then Sum.inl () else Sum.inr (π i, ω i)) =
    (if i ∈ retained p z.2 then Sum.inl ()
      else Sum.inr (z.1.2.1.val i, pathOf p z.1 i))
  rw [ite_eq_right hi, ite_eq_right hi, hπi, hωi]

theorem entry_of_listChoices (p : SlabParams) (s : SlabSample p)
    (v : Cell p) (L : LabelList p) (hL : L ∈ listChoices p s v)
    (i : Row p) (hi : i ∈ L.entries) : i ∈ eligibleRows p s v := by
  unfold listChoices at hL
  split_ifs at hL with hcount
  · obtain ⟨L', hL', htake⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
    cases htake
    exact Finset.mem_toList.mp
      ((List.mem_permutations.mp hL').mem_iff.mp (List.mem_of_mem_take hi))
  · have hzero : L = ⟨[]⟩ := Finset.mem_singleton.mp hL
    simp only [hzero, List.not_mem_nil] at hi

theorem retained_eligible (p : SlabParams) (z : Marked p)
    (hz : selected p z) (i : Row p) (hi : i ∈ retained p z.2) :
    eligible p z.1 i := by
  obtain ⟨v, _, hiv⟩ := Finset.mem_biUnion.mp hi
  exact (Finset.mem_filter.mp
    (entry_of_listChoices p z.1 v (z.2 v) (hz.2 v) i
      (List.mem_toFinset.mp hiv))).2.2

theorem retained_slot_original (p : SlabParams) (z : Marked p)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p z) π)
    (i : Row p) (hi : i ∈ retained p z.2) :
    ∃ k ∈ retained p z.2, z.1.2.1.val k = π i := by
  let σ := Equiv.ofBijective _ z.1.2.1.property
  let k := σ.symm (π i)
  have hk : z.1.2.1.val k = π i := σ.apply_symm_apply (π i)
  refine ⟨k, ?_, hk⟩
  by_contra hkI
  have hπk := (matchesFrozen_expose_iff p z π).mp hπ k hkI
  have hki : k = i := π.injective (hπk.trans hk)
  exact hkI (hki ▸ hi)

theorem retained_eligible_reconstruct (p : SlabParams) (z : Marked p)
    (hz : selected p z) (π : Equiv.Perm (Row p))
    (hπ : matchesFrozen p (expose p z) π) (ω : Row p → RowPath p)
    (hω : ∀ i ∈ rows p (expose p z), ω i ∈ permitted p (expose p z) i (π i))
    (i : Row p) (hi : i ∈ retained p z.2) :
    eligible p (reconstruct p (expose p z) π ω).1 i := by
  have he := retained_eligible p z hz i hi
  obtain ⟨k, hk, hki⟩ := retained_slot_original p z π hπ i hi
  have hek := retained_eligible p z hz k hk
  have hp := hω i hi
  change (∀ l, l ≠ i → _) ∧ (∀ l, l ≠ π i → _) ∧ _
  refine ⟨he.1, ?_, ?_⟩
  · change ∀ l, l ≠ π i → s0 p < torusDistance (side p) (z.1.1.2 (π i)) (z.1.1.2 l)
    simpa only [hki] using hek.2.1
  · rw [pathOf_reconstruct]
    exact ⟨hp.1, hp.2.1⟩

theorem frozen_eligible_reconstruct (p : SlabParams) (z : Marked p)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p z) π)
    (ω : Row p → RowPath p)
    (hω : ∀ i ∉ rows p (expose p z), ω i = frozenPath p (expose p z) i)
    (i : Row p) (hi : i ∉ retained p z.2) :
    eligible p (reconstruct p (expose p z) π ω).1 i ↔ eligible p z.1 i := by
  have hπi := (matchesFrozen_expose_iff p z π).mp hπ i hi
  have hωi := (hω i hi).trans (frozenPath_expose p z i hi)
  simp only [eligible, pathOf_reconstruct]
  change ((∀ k, k ≠ i → s0 p < torusDistance (side p) (z.1.1.1 i) (z.1.1.1 k)) ∧
    (∀ l, l ≠ π i → s0 p < torusDistance (side p) (z.1.1.2 (π i)) (z.1.1.2 l)) ∧
    halfMinus p (z.1.1.1 i) (ω i) ∧ halfPlus p (z.1.1.2 (π i)) (ω i)) ↔ _
  rw [hπi, hωi]

theorem exposure_reconstruct (p : SlabParams) (z : Marked p)
    (hz : selected p z) (π : Equiv.Perm (Row p))
    (hπ : matchesFrozen p (expose p z) π) (ω : Row p → RowPath p)
    (hret : ∀ i ∈ rows p (expose p z), ω i ∈ permitted p (expose p z) i (π i))
    (hfr : ∀ i ∉ rows p (expose p z), ω i = frozenPath p (expose p z) i) :
    expose p (reconstruct p (expose p z) π ω) = expose p z := by
  refine Prod.ext rfl ?_
  apply Prod.ext
  · funext i
    apply congrArg (fun q : Prop => decide q)
    apply propext
    by_cases hi : i ∈ retained p z.2
    · exact iff_of_true
        (retained_eligible_reconstruct p z hz π hπ ω hret i hi)
        (retained_eligible p z hz i hi)
    · exact frozen_eligible_reconstruct p z π hπ ω hfr i hi
  · refine Prod.ext rfl ?_
    funext i
    by_cases hi : i ∈ retained p z.2
    · change (if i ∈ retained p z.2 then Sum.inl () else _) = _
      simp only [expose, ite_eq_left hi]
    · exact reconstructed_frozen_code p z π ω hπ hfr i hi

theorem allocationLaw_reconstruct (hw : AllocationWeightsInvariant)
    (p : SlabParams) (hs : standing p) (z : Marked p) (hz : selected p z)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p z) π)
    (ω : Row p → RowPath p)
    (hret : ∀ i ∈ rows p (expose p z), ω i ∈ permitted p (expose p z) i (π i))
    (hfr : ∀ i ∉ rows p (expose p z), ω i = frozenPath p (expose p z) i) :
    allocationLaw p (reconstruct p (expose p z) π ω).1 = allocationLaw p z.1 := by
  unfold allocationLaw listLaw
  congr 1
  funext v
  rw [hw p hs z hz π hπ ω hret hfr v]

theorem selected_reconstruct_iff (hw : AllocationWeightsInvariant)
    (hsurv : SurvivalFactorizationStatement) (p : SlabParams) (hs : standing p)
    (z : Marked p) (hz : selected p z) (π : Equiv.Perm (Row p))
    (hπ : matchesFrozen p (expose p z) π) (ω : Row p → RowPath p)
    (hret : ∀ i ∈ rows p (expose p z), ω i ∈ permitted p (expose p z) i (π i))
    (hfr : ∀ i ∉ rows p (expose p z), ω i = frozenPath p (expose p z) i) :
    selected p (reconstruct p (expose p z) π ω) ↔ pairCheck p (expose p z) ω := by
  have hchoices : ∀ v, (reconstruct p (expose p z) π ω).2 v ∈
      listChoices p (reconstruct p (expose p z) π ω).1 v := by
    intro v
    rw [hw p hs z hz π hπ ω hret hfr v]
    exact hz.2 v
  exact (and_iff_left hchoices).trans
    (hsurv p hs (expose p z) ⟨z, hz, rfl⟩ π hπ ω hret hfr)

end SFLean.Full.W.LTX020
