module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX038

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem pathOf_joinRows (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (z : Row p → Path) (i : Row p) :
    pathOf p (reconstruct p E π z).1 i = z i := by
  rfl

theorem joinRows_pathOf (p : Parameters) (s : SlabSample p) :
    joinRows p (pathOf p s) = s.2.2 := by
  ext t i
  rfl

theorem continuous_joinRows (p : Parameters) : Continuous (joinRows p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (Row p → Path) × Time => fun i => q.1 i q.2)
  fun_prop

theorem measurable_reconstruct (p : Parameters) (π : Equiv.Perm (Row p)) :
    Measurable (fun q : Exposed p × (Row p → Path) => reconstruct p q.1 π q.2) := by
  exact (measurable_fst.fst.prodMk (measurable_const.prodMk
    ((continuous_joinRows p).measurable.comp measurable_snd))).prodMk
      measurable_fst.snd.snd.fst

theorem reconstruct_expose (p : Parameters) (w : Marked p) :
    reconstruct p (expose p w)
      (Equiv.ofBijective _ w.1.2.1.property) (pathOf p w.1) = w := by
  rcases w with ⟨⟨cuts, π, x⟩, L⟩
  rfl

theorem encoding_holds : EncodingStatement := by
  intro p _ w _
  exact reconstruct_expose p w

theorem rows_expose (p : Parameters) (w : Marked p) :
    rows p (expose p w) = retained p w.2 := rfl

theorem frozen_expose (p : Parameters) (w : Marked p) (i : Row p)
    (hi : i ∉ retained p w.2) :
    (expose p w).2.2.2 i = Sum.inr (w.1.2.1.val i, pathOf p w.1 i) := by
  simp only [expose, if_neg hi]

theorem frozenPath_expose (p : Parameters) (w : Marked p) (i : Row p)
    (hi : i ∉ retained p w.2) :
    frozenPath p (expose p w) i = pathOf p w.1 i := by
  unfold frozenPath
  rw [frozen_expose p w i hi]

theorem matchesFrozen_expose_iff (p : Parameters) (w : Marked p)
    (π : Equiv.Perm (Row p)) :
    matchesFrozen p (expose p w) π ↔
      ∀ i ∉ retained p w.2, π i = w.1.2.1.val i := by
  constructor
  · intro h i hi
    exact h i _ _ (frozen_expose p w i hi)
  · intro h i j z hz
    by_cases hi : i ∈ retained p w.2
    · simp [expose, hi] at hz
    · rw [frozen_expose p w i hi] at hz
      have he := congrArg Prod.fst (Sum.inr.inj hz)
      exact (h i hi).trans he

theorem actual_matchesFrozen (p : Parameters) (w : Marked p) :
    matchesFrozen p (expose p w) (Equiv.ofBijective _ w.1.2.1.property) := by
  rw [matchesFrozen_expose_iff]
  exact fun _ _ => rfl

theorem slot_expose_iff (p : Parameters) (w : Marked p) (i : Row p) :
    w.1.2.1.val i ∈ slots p (expose p w) ↔ i ∈ retained p w.2 := by
  simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hi
    exact h i (pathOf p w.1 i) (frozen_expose p w i hi)
  · intro hi k z hz
    by_cases hk : k ∈ retained p w.2
    · simp [expose, hk] at hz
    · rw [frozen_expose p w k hk] at hz
      have he := w.1.2.1.property.1 (congrArg Prod.fst (Sum.inr.inj hz))
      exact hk (he ▸ hi)

theorem permutation_extension (p : Parameters) (w : Marked p)
    (τ : Row p → Row p)
    (ht : Set.BijOn τ (rows p (expose p w)) (slots p (expose p w))) :
    ∃! π : Equiv.Perm (Row p), matchesFrozen p (expose p w) π ∧
      ∀ i ∈ rows p (expose p w), π i = τ i := by
  let f : Row p → Row p := fun i =>
    if i ∈ retained p w.2 then τ i else w.1.2.1.val i
  have hf : Function.Injective f := by
    intro i k he
    by_cases hi : i ∈ retained p w.2 <;> by_cases hk : k ∈ retained p w.2
    · simp only [f, if_pos hi, if_pos hk] at he
      exact ht.injOn hi hk he
    · simp only [f, if_pos hi, if_neg hk] at he
      have hs := ht.mapsTo hi
      rw [he] at hs
      exact False.elim (hk ((slot_expose_iff p w k).mp hs))
    · simp only [f, if_neg hi, if_pos hk] at he
      have hs := ht.mapsTo hk
      rw [← he] at hs
      exact False.elim (hi ((slot_expose_iff p w i).mp hs))
    · simp only [f, if_neg hi, if_neg hk] at he
      exact w.1.2.1.property.1 he
  let π : Equiv.Perm (Row p) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hπ : matchesFrozen p (expose p w) π := by
    rw [matchesFrozen_expose_iff]
    intro i hi
    exact if_neg hi
  refine ⟨π, ⟨hπ, ?_⟩, ?_⟩
  · intro i hi
    exact if_pos hi
  · intro π' hπ'
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ retained p w.2
    · exact (hπ'.2 i hi).trans (if_pos hi).symm
    · exact ((matchesFrozen_expose_iff p w π').mp hπ'.1 i hi).trans (if_neg hi).symm

theorem permutation_extension_holds : PermutationExtensionStatement := by
  intro p _ E hE τ ht
  obtain ⟨w, _, rfl⟩ := hE
  exact permutation_extension p w τ ht

end SFLean.Full.W.LNX038
