module

public import SFLean.Full.Torus.Exposure
public import SFLean.Statements.Surgery.Defs

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace SFLean.Full.W.F2LTO024

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem rows_expose (p : SlabParams) (z : Marked p) :
    rows p (expose p z) = retained p z.2 := rfl

theorem frozen_expose (p : SlabParams) (z : Marked p) (i : Row p)
    (hi : i ∉ rows p (expose p z)) :
    (expose p z).2.2.2 i = Sum.inr (z.1.2.1.val i, pathOf p z.1 i) := by
  change i ∉ retained p z.2 at hi
  simp only [expose, ite_eq_right hi]

theorem hidden_expose (p : SlabParams) (z : Marked p) (i : Row p)
    (hi : i ∈ rows p (expose p z)) :
    (expose p z).2.2.2 i = Sum.inl () := by
  change i ∈ retained p z.2 at hi
  simp only [expose, ite_eq_left hi]

theorem slot_mem_expose_iff (p : SlabParams) (z : Marked p) (i : Row p) :
    z.1.2.1.val i ∈ slots p (expose p z) ↔ i ∈ rows p (expose p z) := by
  constructor
  · intro h
    by_contra hi
    have hh := (Finset.mem_filter.mp h).2 i (pathOf p z.1 i)
    exact hh (frozen_expose p z i hi)
  · intro hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro k ω hk
    by_cases hkr : k ∈ rows p (expose p z)
    · rw [hidden_expose p z k hkr] at hk
      cases hk
    · have hpair := Sum.inr.inj ((frozen_expose p z k hkr).symm.trans hk)
      have hki := z.1.2.1.property.1 (congrArg Prod.fst hpair)
      exact hkr (hki ▸ hi)

theorem slots_expose (p : SlabParams) (z : Marked p) :
    slots p (expose p z) = (rows p (expose p z)).image z.1.2.1.val := by
  ext j
  obtain ⟨i, rfl⟩ := z.1.2.1.property.2 j
  rw [slot_mem_expose_iff]
  simp only [Finset.mem_image]
  constructor
  · intro hi
    exact ⟨i, hi, rfl⟩
  · rintro ⟨k, hk, hki⟩
    exact z.1.2.1.property.1 hki ▸ hk

def retainedEquiv (p : SlabParams) (z : Marked p) :
    ↥(rows p (expose p z)) ≃ ↥(slots p (expose p z)) :=
  Equiv.ofBijective
    (fun i => ⟨z.1.2.1.val i, (slot_mem_expose_iff p z i).2 i.property⟩)
    ⟨fun i k h => Subtype.ext (z.1.2.1.property.1 (congrArg Subtype.val h)), by
      intro j
      obtain ⟨i, hi⟩ := z.1.2.1.property.2 j.val
      refine ⟨⟨i, (slot_mem_expose_iff p z i).1 ?_⟩, Subtype.ext hi⟩
      exact hi ▸ j.property⟩

theorem retainedEquiv_apply (p : SlabParams) (z : Marked p)
    (i : ↥(rows p (expose p z))) :
    (retainedEquiv p z i).val = z.1.2.1.val i := rfl

theorem rows_slots_card (p : SlabParams) (E : Exposed p) (hE : attained p E) :
    (rows p E).card = (slots p E).card := by
  obtain ⟨z, _, rfl⟩ := hE
  simpa only [Fintype.card_coe] using Fintype.card_congr (retainedEquiv p z)

theorem original_matchesFrozen (p : SlabParams) (z : Marked p) :
    matchesFrozen p (expose p z) (Equiv.ofBijective _ z.1.2.1.property) := by
  intro i j ω h
  by_cases hi : i ∈ rows p (expose p z)
  · rw [hidden_expose p z i hi] at h
    cases h
  · have hpair := Sum.inr.inj ((frozen_expose p z i hi).symm.trans h)
    exact congrArg Prod.fst hpair

theorem frozenPath_expose (p : SlabParams) (z : Marked p) (i : Row p)
    (hi : i ∉ rows p (expose p z)) :
    frozenPath p (expose p z) i = pathOf p z.1 i := by
  simp only [frozenPath, frozen_expose p z i hi]

theorem pathOf_reconstruct (p : SlabParams) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (ω : Row p → RowPath p) (i : Row p) :
    pathOf p (reconstruct p E π ω).1 i = ω i := by
  ext t c
  rfl

theorem frozen_eligibility_original (p : SlabParams) (z : Marked p)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p (expose p z) π)
    (ω : Row p → RowPath p)
    (hω : ∀ i ∉ rows p (expose p z), ω i = frozenPath p (expose p z) i)
    (i : Row p) (hi : i ∉ rows p (expose p z)) :
    eligible p (reconstruct p (expose p z) π ω).1 i ↔ eligible p z.1 i := by
  have hπi : π i = z.1.2.1.val i := hπ i _ _ (frozen_expose p z i hi)
  have hωi : ω i = pathOf p z.1 i := (hω i hi).trans (frozenPath_expose p z i hi)
  simp only [eligible]
  rw [pathOf_reconstruct, hωi]
  simp only [reconstruct, expose, hπi]

theorem frozenEligibility : FrozenEligibilityInvariantStatement := by
  intro p _ z _ π hπ ω hω i hi
  exact frozen_eligibility_original p z π hπ ω hω i hi

theorem joinRows_pathOf (p : SlabParams) (s : SlabSample p) :
    joinRows p (pathOf p s) = s.2.2 := by
  ext t i c
  rfl

theorem reconstruct_original (p : SlabParams) (z : Marked p) :
    reconstruct p (expose p z) (Equiv.ofBijective _ z.1.2.1.property)
      (pathOf p z.1) = z := by
  simp only [reconstruct, expose, joinRows_pathOf]
  rfl

theorem fiberEncoding : FiberEncodingStatement := by
  intro p _ z _
  exact reconstruct_original p z

theorem extend_retained (p : SlabParams) (z : Marked p) (τ : Row p → Row p)
    (hτ : Set.BijOn τ (rows p (expose p z)) (slots p (expose p z))) :
    ∃! π : Equiv.Perm (Row p), matchesFrozen p (expose p z) π ∧
      ∀ i ∈ rows p (expose p z), π i = τ i := by
  let f : Row p → Row p := fun i =>
    if i ∈ rows p (expose p z) then τ i else z.1.2.1.val i
  have hbij : Function.Bijective f := by
    constructor
    · intro i k heq
      by_cases hi : i ∈ rows p (expose p z)
      · by_cases hk : k ∈ rows p (expose p z)
        · exact hτ.2.1 hi hk
            (by simpa only [f, ite_eq_left hi, ite_eq_left hk] using heq)
        · have heq' : τ i = z.1.2.1.val k := by
            simpa only [f, ite_eq_left hi, ite_eq_right hk] using heq
          exact False.elim (hk ((slot_mem_expose_iff p z k).1 (heq' ▸ hτ.1 hi)))
      · by_cases hk : k ∈ rows p (expose p z)
        · have heq' : z.1.2.1.val i = τ k := by
            simpa only [f, ite_eq_right hi, ite_eq_left hk] using heq
          exact False.elim (hi ((slot_mem_expose_iff p z i).1 (heq' ▸ hτ.1 hk)))
        · exact z.1.2.1.property.1
            (by simpa only [f, ite_eq_right hi, ite_eq_right hk] using heq)
    · intro j
      by_cases hj : j ∈ slots p (expose p z)
      · obtain ⟨i, hi, hij⟩ := hτ.2.2 hj
        change i ∈ rows p (expose p z) at hi
        exact ⟨i, by simp only [f, ite_eq_left hi, hij]⟩
      · obtain ⟨i, rfl⟩ := z.1.2.1.property.2 j
        have hi : i ∉ rows p (expose p z) :=
          fun hi => hj ((slot_mem_expose_iff p z i).2 hi)
        exact ⟨i, by simp only [f, ite_eq_right hi]⟩
  let π := Equiv.ofBijective f hbij
  refine ⟨π, ⟨?_, ?_⟩, ?_⟩
  · intro i j ω h
    by_cases hi : i ∈ rows p (expose p z)
    · rw [hidden_expose p z i hi] at h
      cases h
    · have hpair := Sum.inr.inj ((frozen_expose p z i hi).symm.trans h)
      simpa only [π, Equiv.ofBijective_apply, f, ite_eq_right hi]
        using congrArg Prod.fst hpair
  · intro i hi
    simp only [π, Equiv.ofBijective_apply, f, ite_eq_left hi]
  · intro π' hπ'
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ rows p (expose p z)
    · simpa only [π, Equiv.ofBijective_apply, f, ite_eq_left hi] using hπ'.2 i hi
    · have h := hπ'.1 i _ _ (frozen_expose p z i hi)
      simpa only [π, Equiv.ofBijective_apply, f, ite_eq_right hi] using h

theorem permutationExtension : PermutationExtensionStatement := by
  intro p _ E hE τ hτ
  obtain ⟨z, _, rfl⟩ := hE
  exact extend_retained p z τ hτ

theorem marked_eq_of_coordinates (p : SlabParams) (z z' : Marked p)
    (hE : expose p z = expose p z')
    (hπ : ∀ i ∈ rows p (expose p z), z.1.2.1.val i = z'.1.2.1.val i)
    (hω : ∀ i ∈ rows p (expose p z), pathOf p z.1 i = pathOf p z'.1 i) : z = z' := by
  have hπall : z.1.2.1.val = z'.1.2.1.val := by
    funext i
    by_cases hi : i ∈ rows p (expose p z)
    · exact hπ i hi
    · have hi' : i ∉ rows p (expose p z') := by rw [← hE]; exact hi
      have h := congrArg (fun E : Exposed p => E.2.2.2 i) hE
      rw [frozen_expose p z i hi, frozen_expose p z' i hi'] at h
      exact congrArg Prod.fst (Sum.inr.inj h)
  have hωall : pathOf p z.1 = pathOf p z'.1 := by
    funext i
    by_cases hi : i ∈ rows p (expose p z)
    · exact hω i hi
    · have hi' : i ∉ rows p (expose p z') := by rw [← hE]; exact hi
      have h := congrArg (fun E : Exposed p => E.2.2.2 i) hE
      rw [frozen_expose p z i hi, frozen_expose p z' i hi'] at h
      exact congrArg Prod.snd (Sum.inr.inj h)
  have hperm : Equiv.ofBijective _ z.1.2.1.property =
      Equiv.ofBijective _ z'.1.2.1.property := by
    apply Equiv.ext
    intro i
    exact congrFun hπall i
  calc
    z = reconstruct p (expose p z) (Equiv.ofBijective _ z.1.2.1.property)
        (pathOf p z.1) := (reconstruct_original p z).symm
    _ = reconstruct p (expose p z') (Equiv.ofBijective _ z'.1.2.1.property)
        (pathOf p z'.1) := by rw [hE, hperm, hωall]
    _ = z' := reconstruct_original p z'

def rawCoordinates (p : SlabParams) (z : Marked p) :
    Σ E : Exposed p, SFLean.Surgery.State ↥(rows p E) ↥(slots p E) (RowPath p) :=
  ⟨expose p z, ⟨retainedEquiv p z, fun i => pathOf p z.1 i⟩⟩

theorem rawCoordinates_injective (p : SlabParams) :
    Function.Injective (rawCoordinates p) := by
  intro z z' h
  have hE : expose p z = expose p z' := congrArg Sigma.fst h
  apply marked_eq_of_coordinates p z z' hE
  · intro i hi
    have hi' : i ∈ rows p (expose p z') := by rw [← hE]; exact hi
    have hm := congrArg (fun y : Σ E : Exposed p,
        SFLean.Surgery.State ↥(rows p E) ↥(slots p E) (RowPath p) =>
      if hi : i ∈ rows p y.1 then (y.2.matching ⟨i, hi⟩).val else i) h
    change (if hi : i ∈ rows p (expose p z) then (retainedEquiv p z ⟨i, hi⟩).val else i) =
      (if hi : i ∈ rows p (expose p z') then (retainedEquiv p z' ⟨i, hi⟩).val else i) at hm
    simpa only [dite_eq_left hi, dite_eq_left hi', retainedEquiv_apply] using hm
  · intro i hi
    have hi' : i ∈ rows p (expose p z') := by rw [← hE]; exact hi
    have hm := congrArg (fun y : Σ E : Exposed p,
        SFLean.Surgery.State ↥(rows p E) ↥(slots p E) (RowPath p) =>
      if hi : i ∈ rows p y.1 then y.2.paths ⟨i, hi⟩
        else ContinuousMap.const Time 0) h
    change (if hi : i ∈ rows p (expose p z) then pathOf p z.1 i
        else ContinuousMap.const Time 0) =
      (if hi : i ∈ rows p (expose p z') then pathOf p z'.1 i
        else ContinuousMap.const Time 0) at hm
    simpa only [dite_eq_left hi, dite_eq_left hi'] using hm

def allHiddenExposure (p : SlabParams) : Exposed p :=
  ((0, 0), (fun _ => false, (fun _ => ⟨[]⟩, fun _ => Sum.inl ())))

theorem allHiddenExposure_rows (p : SlabParams) :
    rows p (allHiddenExposure p) = ∅ := by
  ext i
  simp [rows, retained, allHiddenExposure]

theorem allHiddenExposure_slots (p : SlabParams) :
    slots p (allHiddenExposure p) = Finset.univ := by
  simp [slots, allHiddenExposure]

theorem allHiddenExposure_not_attained (p : SlabParams) (hN : 0 < p.N) :
    ¬ attained p (allHiddenExposure p) := by
  intro h
  have hc := rows_slots_card p _ h
  simp only [allHiddenExposure_rows, allHiddenExposure_slots, Finset.card_empty,
    Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem allHiddenExposure_unbalanced (p : SlabParams) (hN : 0 < p.N) :
    ¬ Nonempty (↥(rows p (allHiddenExposure p)) ≃ ↥(slots p (allHiddenExposure p))) := by
  rintro ⟨e⟩
  have hc := Fintype.card_congr e
  simp only [Fintype.card_coe, allHiddenExposure_rows, allHiddenExposure_slots,
    Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hc
  omega

end SFLean.Full.W.F2LTO024
