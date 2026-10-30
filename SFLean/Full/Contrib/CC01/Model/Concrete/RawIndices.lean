module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Coding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def localFiber (p : Parameters) (E : Exposed p) :
    SFLean.Surgery.Fiber ↥(rowSet p E) ↥(slotSet p E) Path where
  K i j := rowKernel p E i.val j.val
  permitted i j := permitted p E i.val j.val
  ok i k := {z | pass p E i.val k.val z.1 z.2}

theorem localFiber_laws (p : Parameters) (E : Exposed p) :
    SFLean.Surgery.FiberLaws (localFiber p E) := by
  refine ⟨fun i j => SFLean.Full.W.LNX039.finite_rowKernel p E i.val j.val,
    ?_, ?_, ?_, fun i k w z => SFLean.Full.W.LNX045.pass_swap p E i.val k.val w z⟩
  · intro i j
    exact (SFLean.Full.W.LNX039.measurable_permitted p i.val j.val).preimage
      ((measurable_const (a := E)).prodMk (measurable_id (α := Path)))
  · intro i j
    have hm := (SFLean.Full.W.LNX039.measurable_permitted p i.val j.val).preimage
      ((measurable_const (a := E)).prodMk (measurable_id (α := Path)))
    change MeasurableSet (permitted p E i.val j.val) at hm
    change rowKernel p E i.val j.val (permitted p E i.val j.val)ᶜ = 0
    rw [rowKernel, Measure.restrict_apply hm.compl]
    simp
  · intro i k
    have hh := (SFLean.Full.W.LNX045.measurableSet_pass p i.val k.val).preimage
      ((measurable_const (a := E)).prodMk (measurable_id (α := Path × Path)))
    convert hh using 1
    ext z
    rfl

theorem matching_slots_iff (p : Parameters) (E : Exposed p) (hE : attained p E)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p E π) (i : Row p) :
    π i ∈ slots p E ↔ i ∈ rows p E := by
  obtain ⟨z, _, rfl⟩ := hE
  constructor
  · intro hi
    by_contra hn
    have he := (SFLean.Full.W.LNX038.matchesFrozen_expose_iff p z π).1 hπ i hn
    rw [he] at hi
    exact hn ((SFLean.Full.W.LNX038.slot_expose_iff p z i).1 hi)
  · intro hi
    change i ∈ retained p z.2 at hi
    simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k w hk
    have hki : k = i := π.injective (hπ k (π i) w hk)
    subst k
    simp only [expose, ite_eq_left hi] at hk
    cases hk

theorem matching_bijOn (p : Parameters) (E : Exposed p) (hE : attained p E)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p E π) :
    Set.BijOn π (rowSet p E) (slotSet p E) := by
  rw [rowSet_attained p E hE, slotSet_attained p E hE]
  refine ⟨fun i hi => (matching_slots_iff p E hE π hπ i).2 hi,
    π.injective.injOn, ?_⟩
  intro j hj
  refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
  apply (matching_slots_iff p E hE π hπ _).1
  simpa only [Equiv.apply_symm_apply, Finset.mem_coe] using hj

def matchingIndex (p : Parameters) (E : Exposed p) (hE : attained p E)
    (π : {π : Equiv.Perm (Row p) // matchesFrozen p E π}) :
    ↥(rowSet p E) ≃ ↥(slotSet p E) :=
  (matching_bijOn p E hE π.val π.property).equiv π.val

theorem matchingIndex_apply (p : Parameters) (E : Exposed p) (hE : attained p E)
    (π : {π : Equiv.Perm (Row p) // matchesFrozen p E π}) (i : ↥(rowSet p E)) :
    (matchingIndex p E hE π i).val = π.val i.val := rfl

theorem matchingIndex_injective (p : Parameters) (E : Exposed p) (hE : attained p E) :
    Function.Injective (matchingIndex p E hE) := by
  intro π ρ hh
  apply Subtype.ext
  obtain ⟨z, hz, rfl⟩ := hE
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ rows p (expose p z)
  · have hir : i ∈ rowSet p (expose p z) := by
      rwa [rowSet_attained p (expose p z) ⟨z,hz,rfl⟩]
    exact congrArg (fun τ : ↥(rowSet p (expose p z)) ≃ ↥(slotSet p (expose p z)) =>
      (τ ⟨i,hir⟩).val) hh
  · exact ((SFLean.Full.W.LNX038.matchesFrozen_expose_iff p z π.val).1 π.property i hi).trans
      ((SFLean.Full.W.LNX038.matchesFrozen_expose_iff p z ρ.val).1 ρ.property i hi).symm

theorem matchingIndex_surjective (p : Parameters) (E : Exposed p) (hE : attained p E) :
    Function.Surjective (matchingIndex p E hE) := by
  intro τ
  let g : Row p → Row p := fun i =>
    if hi : i ∈ rowSet p E then (τ ⟨i,hi⟩).val else i
  have hg : Set.BijOn g (rowSet p E) (slotSet p E) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      change i ∈ rowSet p E at hi
      change g i ∈ slotSet p E
      simpa only [g, dite_eq_left hi] using (τ ⟨i,hi⟩).property
    · intro i hi j hj hh
      change i ∈ rowSet p E at hi
      change j ∈ rowSet p E at hj
      simp only [g, dite_eq_left hi, dite_eq_left hj] at hh
      exact congrArg Subtype.val (τ.injective (Subtype.ext hh))
    · intro j hj
      refine ⟨(τ.symm ⟨j,hj⟩).val, (τ.symm ⟨j,hj⟩).property, ?_⟩
      simp only [g, dite_eq_left (τ.symm ⟨j,hj⟩).property, τ.apply_symm_apply]
  rw [rowSet_attained p E hE, slotSet_attained p E hE] at hg
  obtain ⟨z,hz,rfl⟩ := hE
  obtain ⟨π, ⟨hπ, hret⟩, _⟩ := SFLean.Full.W.LNX038.permutation_extension p z g hg
  refine ⟨⟨π,hπ⟩, ?_⟩
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change π i.val = (τ i).val
  rw [hret i.val (by simpa only [rowSet_attained p (expose p z) ⟨z,hz,rfl⟩] using i.property)]
  exact dite_eq_left i.property

def matchingIndexEquiv (p : Parameters) (E : Exposed p) (hE : attained p E) :
    {π : Equiv.Perm (Row p) // matchesFrozen p E π} ≃
      (↥(rowSet p E) ≃ ↥(slotSet p E)) :=
  Equiv.ofBijective (matchingIndex p E hE)
    ⟨matchingIndex_injective p E hE, matchingIndex_surjective p E hE⟩

end SFLean.Full.Contrib.CC01.Model.Concrete
