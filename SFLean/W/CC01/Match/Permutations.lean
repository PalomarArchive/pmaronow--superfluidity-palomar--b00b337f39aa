module

public import SFLean.W.CC01.Match.Products
public import SFLean.W.LTX018.PermutationExtension
public import SFLean.W.LTX020.Fibers

@[expose] public section

noncomputable section
open Set
open scoped Classical

namespace SFLean.Full.W.CC01.Match
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR
open SFLean.Full.W.F2LTO026 (rowEquiv slotEquiv)

theorem matching_slots_iff (p : SlabParams) (E : Exposed p) (hE : attained p E)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p E π) (i : Row p) :
    π i ∈ slots p E ↔ i ∈ rows p E := by
  obtain ⟨z, _, rfl⟩ := hE
  constructor
  · intro hi
    by_contra hn
    have he := (SFLean.Full.W.LTX018.matchesFrozen_expose_iff p z π).1 hπ i hn
    rw [he] at hi
    exact hn ((SFLean.Full.W.LTX018.original_slot_retained_iff p z i).1 hi)
  · intro hi
    obtain ⟨k, hk, he⟩ := SFLean.Full.W.LTX020.retained_slot_original p z π hπ i hi
    rw [← he]
    exact (SFLean.Full.W.LTX018.original_slot_retained_iff p z k).2 hk

theorem matching_bijOn (p : SlabParams) (E : Exposed p) (hE : attained p E)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p E π) :
    Set.BijOn π (rows p E) (slots p E) := by
  refine ⟨fun i hi => (matching_slots_iff p E hE π hπ i).2 hi,
    π.injective.injOn, ?_⟩
  intro j hj
  refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
  apply (matching_slots_iff p E hE π hπ _).1
  simpa only [Equiv.apply_symm_apply, Finset.mem_coe] using hj

def physicalMatching (p : SlabParams) (E : Exposed p) (hE : attained p E)
    (π : {π : Equiv.Perm (Row p) // matchesFrozen p E π}) :
    ↥(rows p E) ≃ ↥(slots p E) :=
  (matching_bijOn p E hE π.val π.property).equiv π.val

def genericMatching {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (π : {π : Equiv.Perm (Row p) // matchesFrozen p E π}) :
    A.seed.I (A.expEquiv E) ≃ A.seed.J (A.expEquiv E) :=
  ((rowEquiv ha E hE).trans (physicalMatching p E hE π)).trans (slotEquiv ha E hE).symm

theorem genericMatching_apply {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (π : {π : Equiv.Perm (Row p) // matchesFrozen p E π})
    (i : A.seed.I (A.expEquiv E)) :
    (slotEquiv ha E hE (genericMatching ha E hE π i)).val =
      π.val (rowEquiv ha E hE i).val := by
  change ((slotEquiv ha E hE) ((slotEquiv ha E hE).symm
    (physicalMatching p E hE π (rowEquiv ha E hE i)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem frozen_ext (p : SlabParams) (E : Exposed p) (hE : attained p E)
    (π ρ : Equiv.Perm (Row p)) (hπ : matchesFrozen p E π) (hρ : matchesFrozen p E ρ)
    (hret : ∀ i ∈ rows p E, π i = ρ i) : π = ρ := by
  obtain ⟨z, _, rfl⟩ := hE
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ rows p (expose p z)
  · exact hret i hi
  · exact ((SFLean.Full.W.LTX018.matchesFrozen_expose_iff p z π).1 hπ i hi).trans
      ((SFLean.Full.W.LTX018.matchesFrozen_expose_iff p z ρ).1 hρ i hi).symm

theorem genericMatching_injective {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E) :
    Function.Injective (genericMatching ha E hE) := by
  intro π ρ h
  apply Subtype.ext
  apply frozen_ext p E hE π.val ρ.val π.property ρ.property
  intro r hr
  let e : A.seed.I (A.expEquiv E) ≃ ↥(rows p E) := rowEquiv ha E hE
  let i := e.symm ⟨r, hr⟩
  have hh := congrArg (fun τ : A.seed.I (A.expEquiv E) ≃ A.seed.J (A.expEquiv E) =>
    (slotEquiv ha E hE (τ i)).val) h
  rw [genericMatching_apply, genericMatching_apply] at hh
  change π.val (e (e.symm ⟨r, hr⟩)).val = ρ.val (e (e.symm ⟨r, hr⟩)).val at hh
  simpa only [Equiv.apply_symm_apply] using hh

theorem genericMatching_surjective {c : Choices} {p : SlabParams}
    {A : SurgeryAdapter p} (ha : EncodingAgreementV2 c p A) (hp : standing p)
    (E : Exposed p) (hE : attained p E) :
    Function.Surjective (genericMatching ha E hE) := by
  intro τ
  let e : A.seed.I (A.expEquiv E) ≃ ↥(rows p E) := rowEquiv ha E hE
  let f : A.seed.J (A.expEquiv E) ≃ ↥(slots p E) := slotEquiv ha E hE
  let g : Row p → Row p := fun r =>
    if hr : r ∈ rows p E then (f (τ (e.symm ⟨r, hr⟩))).val else r
  have hg : Set.BijOn g (rows p E) (slots p E) := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      change r ∈ rows p E at hr
      change g r ∈ slots p E
      simpa only [g, dite_eq_left hr] using (f (τ (e.symm ⟨r, hr⟩))).property
    · intro r hr s hs he
      change r ∈ rows p E at hr
      change s ∈ rows p E at hs
      have he' : f (τ (e.symm ⟨r, hr⟩)) = f (τ (e.symm ⟨s, hs⟩)) :=
        Subtype.ext (by simpa only [g, dite_eq_left hr, dite_eq_left hs] using he)
      exact congrArg Subtype.val (e.symm.injective (τ.injective (f.injective he')))
    · intro s hs
      let i := τ.symm (f.symm ⟨s, hs⟩)
      refine ⟨(e i).val, (e i).property, ?_⟩
      change (if hr : (e i).val ∈ rows p E then
        (f (τ (e.symm ⟨(e i).val, hr⟩))).val else (e i).val) = s
      rw [dite_eq_left (e i).property]
      change (f (τ (e.symm (e i)))).val = s
      simp only [Equiv.symm_apply_apply, i, Equiv.apply_symm_apply]
  obtain ⟨π, ⟨hπ, hπret⟩, _⟩ :=
    SFLean.Full.W.LTX018.PermutationExtensionStatement_holds p hp E hE g hg
  refine ⟨⟨π, hπ⟩, ?_⟩
  apply Equiv.ext
  intro i
  apply f.injective
  apply Subtype.ext
  have happ : (f (genericMatching ha E hE ⟨π, hπ⟩ i)).val = π (e i).val :=
    genericMatching_apply ha E hE ⟨π, hπ⟩ i
  rw [happ]
  have hpi := hπret (e i).val (e i).property
  change π (e i).val = _
  rw [hpi]
  change (if hr : (e i).val ∈ rows p E then
    (f (τ (e.symm ⟨(e i).val, hr⟩))).val else (e i).val) = _
  rw [dite_eq_left (e i).property]
  change (f (τ (e.symm (e i)))).val = _
  rw [Equiv.symm_apply_apply]

def matchingIndexEquiv {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (ha : EncodingAgreementV2 c p A) (hp : standing p) (E : Exposed p)
    (hE : attained p E) :
    {π : Equiv.Perm (Row p) // matchesFrozen p E π} ≃
      (A.seed.I (A.expEquiv E) ≃ A.seed.J (A.expEquiv E)) :=
  Equiv.ofBijective (genericMatching ha E hE)
    ⟨genericMatching_injective ha E hE, genericMatching_surjective ha hp E hE⟩

end SFLean.Full.W.CC01.Match
