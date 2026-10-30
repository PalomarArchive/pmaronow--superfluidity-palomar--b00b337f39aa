module

public import SFLean.Full.Torus.Exposure

@[expose] public section

/-! Extension of a retained matching by the recorded frozen assignments. -/

open scoped Classical

namespace SFLean.Full.W.LTX018

open SFLean.Full.Torus

theorem bijective_patch {α : Type*} (s t : Set α) (f g : α → α)
    (hf : Function.Bijective f) (hst : ∀ i, f i ∈ t ↔ i ∈ s)
    (hg : Set.BijOn g s t) :
    Function.Bijective (fun i => if i ∈ s then g i else f i) := by
  constructor
  · intro i k hik
    by_cases hi : i ∈ s <;> by_cases hk : k ∈ s
    · exact hg.injOn hi hk (by simpa only [ite_eq_left hi, ite_eq_left hk] using hik)
    · have ht : f k ∈ t := by
        rw [← show g i = f k by simpa only [ite_eq_left hi, ite_eq_right hk] using hik]
        exact hg.mapsTo hi
      exact False.elim (hk ((hst k).mp ht))
    · have ht : f i ∈ t := by
        rw [show f i = g k by simpa only [ite_eq_right hi, ite_eq_left hk] using hik]
        exact hg.mapsTo hk
      exact False.elim (hi ((hst i).mp ht))
    · exact hf.1 (by simpa only [ite_eq_right hi, ite_eq_right hk] using hik)
  · intro j
    by_cases hj : j ∈ t
    · obtain ⟨i, hi, hij⟩ := hg.surjOn hj
      exact ⟨i, by simp only [ite_eq_left hi, hij]⟩
    · obtain ⟨i, hij⟩ := hf.2 j
      have hi : i ∉ s := by
        intro his
        exact hj (hij ▸ (hst i).mpr his)
      exact ⟨i, by simp only [ite_eq_right hi, hij]⟩

theorem original_slot_retained_iff (p : SlabParams) (z : Marked p) (i : Row p) :
    z.1.2.1.val i ∈ slots p (expose p z) ↔ i ∈ rows p (expose p z) := by
  change z.1.2.1.val i ∈ slots p (expose p z) ↔ i ∈ retained p z.2
  simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hi
    exact h i (pathOf p z.1 i) (by simp only [expose, ite_eq_right hi])
  · intro hi k ω hk
    by_cases hkr : k ∈ retained p z.2
    · simp only [expose, ite_eq_left hkr, Sum.inl_ne_inr] at hk
    · have hpair : (z.1.2.1.val k, pathOf p z.1 k) = (z.1.2.1.val i, ω) :=
        Sum.inr.inj (by simpa only [expose, ite_eq_right hkr] using hk)
      have hki : k = i := z.1.2.1.property.1 (congrArg Prod.fst hpair)
      exact hkr (hki.symm ▸ hi)

theorem matchesFrozen_expose_iff (p : SlabParams) (z : Marked p)
    (π : Equiv.Perm (Row p)) :
    matchesFrozen p (expose p z) π ↔
      ∀ i ∉ rows p (expose p z), π i = z.1.2.1.val i := by
  constructor
  · intro h i hi
    apply h i (z.1.2.1.val i) (pathOf p z.1 i)
    simp only [expose, ite_eq_right (show i ∉ retained p z.2 from hi)]
  · intro h i j ω hij
    by_cases hi : i ∈ retained p z.2
    · simp only [expose, ite_eq_left hi, Sum.inl_ne_inr] at hij
    · have hpair : (z.1.2.1.val i, pathOf p z.1 i) = (j, ω) :=
        Sum.inr.inj (by simpa only [expose, ite_eq_right hi] using hij)
      exact (h i hi).trans (congrArg Prod.fst hpair)

theorem PermutationExtensionStatement_holds :
    SFLean.Full.Torus.PermutationExtensionStatement := by
  intro p _ E hE τ hτ
  obtain ⟨z, _, rfl⟩ := hE
  let f : Row p → Row p := fun i =>
    if i ∈ rows p (expose p z) then τ i else z.1.2.1.val i
  have hf : Function.Bijective f := by
    simpa only [f, Finset.mem_coe] using
      bijective_patch (rows p (expose p z)) (slots p (expose p z))
        z.1.2.1.val τ z.1.2.1.property (original_slot_retained_iff p z) hτ
  let π : Equiv.Perm (Row p) := Equiv.ofBijective f hf
  have hπfrozen : matchesFrozen p (expose p z) π := by
    apply (matchesFrozen_expose_iff p z π).mpr
    intro i hi
    change f i = z.1.2.1.val i
    exact ite_eq_right hi
  have hπretained : ∀ i ∈ rows p (expose p z), π i = τ i := by
    intro i hi
    change f i = τ i
    exact ite_eq_left hi
  refine ⟨π, ⟨hπfrozen, hπretained⟩, ?_⟩
  intro σ hσ
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ rows p (expose p z)
  · exact (hσ.2 i hi).trans (hπretained i hi).symm
  · exact ((matchesFrozen_expose_iff p z σ).mp hσ.1 i hi).trans
      ((matchesFrozen_expose_iff p z π).mp hπfrozen i hi).symm

end SFLean.Full.W.LTX018
