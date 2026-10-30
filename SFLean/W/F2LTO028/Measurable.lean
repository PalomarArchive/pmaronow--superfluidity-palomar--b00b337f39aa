module

public import SFLean.W.F2LTO028.Transport

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO028
open SFLean.SkeletonB

theorem finset_measurable_of_members {X C : Type} [MeasurableSpace X] [Countable C]
    (f : X → Finset C) (h : ∀ i, MeasurableSet {x | i ∈ f x}) :
    Measurable[_, ⊤] f := by
  apply @measurable_to_countable' (Finset C) X ⊤ _ _ f
  intro s
  change MeasurableSet {x | f x = s}
  have he : {x | f x = s} = ⋂ i : C, {x | i ∈ f x ↔ i ∈ s} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ s
  · simpa only [hi, iff_true] using h i
  · simp only [hi, iff_false]
    exact (h i).compl

def codedCount (S : SurgeryModel) (a : ℕ) (v : S.Cell) (x : S.X) : ℕ :=
  ((S.rowLabels (S.exposed x)).filter fun i => S.codedAnchor (S.exposed x) i = v ∧
    S.codedGroup (S.exposed x) i = a ∧
    S.codedAccess (S.exposed x) i (S.matchingCode x i) = true).card

theorem codedCount_eq (S : SurgeryModel) (h : S.MeasurableFamilyLaws)
    (hr : ∀ x, S.embed (S.exposed x) (S.decode x) = x) (a : ℕ) (v : S.Cell) (x : S.X) :
    codedCount S a v x = SFLean.Surgery.count (S.rows (S.exposed x)) a
      (S.decode x).matching v := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,ht⟩
  obtain ⟨hi,hj,hrows,hslots,ha,haccess,hcheck,hread⟩ := ht (S.exposed x)
  have hm (i : S.I (S.exposed x)) := (hread (S.decode x) i).1
  simp only [hr] at hm
  unfold codedCount SFLean.Surgery.count
  have he : ((S.rowLabels (S.exposed x)).filter fun i =>
      S.codedAnchor (S.exposed x) i = v ∧ S.codedGroup (S.exposed x) i = a ∧
        S.codedAccess (S.exposed x) i (S.matchingCode x i) = true) =
      ((Finset.univ.filter fun i : S.I (S.exposed x) =>
        (S.rows (S.exposed x)).anch i = v ∧ (S.rows (S.exposed x)).grp i = a ∧
        (S.rows (S.exposed x)).A i ((S.decode x).matching i) = true).image
        (S.rowCode (S.exposed x))) := by
    rw [← hrows]
    ext n
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,hanch,hgroup,hacc⟩
      exact ⟨i, by simpa only [(ha i).1, (ha i).2,
        (haccess i ((S.decode x).matching i)).1, hm] using
          And.intro hanch (And.intro hgroup hacc), rfl⟩
    · rintro ⟨i,hi',rfl⟩
      exact ⟨⟨i,rfl⟩, by simpa only [(ha i).1, (ha i).2,
        (haccess i ((S.decode x).matching i)).1, hm] using hi'⟩
  rw [he, Finset.card_image_of_injective _ hi]

theorem codedCount_measurable (S : SurgeryModel) (h : S.MeasurableFamilyLaws)
    (he : Measurable S.exposed) (a : ℕ) (v : S.Cell) : Measurable (codedCount S a v) := by
  rcases h with ⟨hrows,_,hgrp,hanch,hacc,_,_,hmatch,_,_⟩
  let f := fun x : S.X => (S.rowLabels (S.exposed x)).filter fun i =>
    S.codedAnchor (S.exposed x) i = v ∧ S.codedGroup (S.exposed x) i = a ∧
      S.codedAccess (S.exposed x) i (S.matchingCode x i) = true
  have hf : Measurable[_, ⊤] f := by
    apply finset_measurable_of_members
    intro i
    have hm : MeasurableSet {x : S.X | i ∈ S.rowLabels (S.exposed x)} :=
      (measurableSet_mem_finset i).preimage (hrows.comp he)
    have hg : MeasurableSet {x : S.X | S.codedGroup (S.exposed x) i = a} :=
      ((hgrp i).comp he) (measurableSet_singleton a)
    have ha : MeasurableSet {x : S.X | S.codedAnchor (S.exposed x) i = v} :=
      (hanch i v).preimage he
    have hx : MeasurableSet {x : S.X |
        S.codedAccess (S.exposed x) i (S.matchingCode x i) = true} := by
      have hcode : Measurable (fun x : S.X => (S.exposed x, S.matchingCode x i)) :=
        he.prodMk (hmatch i)
      have hfun : Measurable (fun z : S.Exp × ℕ => S.codedAccess z.1 i z.2) :=
        measurable_from_prod_countable_left (fun j => hacc i j)
      exact (hfun.comp hcode) (measurableSet_singleton true)
    simpa only [f, Finset.mem_filter, Set.ofPred_and] using hm.inter (ha.inter (hg.inter hx))
  exact (@measurable_from_top (Finset ℕ) ℕ _ Finset.card).comp hf

theorem bad_vulnerable_measurable (S : SurgeryModel) [Countable S.Cell]
    (henv : S.envMeas = ⊤) (h : S.MeasurableFamilyLaws) (he : Measurable S.exposed)
    (hr : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (ha : ∀ E, (S.rows E).Λact = S.active)
    (hm : ∀ E, (S.rows E).mstar = S.mst) (a : ℕ) :
    Measurable (S.bad a) ∧ Measurable (S.vulnerable a) := by
  have hf (n : ℕ) : Measurable[_, ⊤] (fun x : S.X =>
      S.active.filter (fun v => codedCount S a v x < n)) := by
    apply finset_measurable_of_members
    intro v
    by_cases hv : v ∈ S.active
    · simpa only [Finset.mem_filter, hv, true_and] using
        measurableSet_lt (codedCount_measurable S h he a v) measurable_const
    · simp only [Finset.mem_filter, hv, false_and, Set.ofPred_false, MeasurableSet.empty]
  constructor
  · have hb : S.bad a = fun x => S.active.filter (fun v => codedCount S a v x < S.mst) := by
      funext x
      simp only [SurgeryModel.bad, SFLean.Surgery.bad, ha, hm, codedCount_eq S h hr]
    rw [hb, henv]
    exact hf _
  · have hb : S.vulnerable a = fun x =>
        S.active.filter (fun v => codedCount S a v x < S.mst+2) := by
      funext x
      simp only [SurgeryModel.vulnerable, SFLean.Surgery.vuln, ha, hm, codedCount_eq S h hr]
    rw [hb, henv]
    exact hf _

theorem standardBorel_of_equiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] (e : X ≃ Y) (he : Measurable e) (hi : Measurable e.symm) :
    StandardBorelSpace Y := by
  letI := upgradeStandardBorel X
  letI : TopologicalSpace Y := TopologicalSpace.induced e.symm inferInstance
  letI : PolishSpace Y := e.symm.polishSpace_induced
  have hb : BorelSpace Y := by
    constructor
    rw [borel_comap, ← BorelSpace.measurable_eq]
    apply le_antisymm
    · intro s hs
      exact MeasurableSpace.measurableSet_comap.mpr
        ⟨e ⁻¹' s, he hs, by ext y; simp⟩
    · exact hi.comap_le
  exact ⟨inferInstance, hb, inferInstance⟩

end SFLean.Full.W.F2LTO028
