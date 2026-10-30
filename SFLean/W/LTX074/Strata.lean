module

public import SFLean.W.LTX074.Coding

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.LTX074

variable (S : SFLean.SkeletonB.SurgeryModel)

theorem tableRows_relabel (h : S.MeasurableFamilyLaws)
    (hr : ∀ e, (S.rows e).Λact = S.active ∧ (S.rows e).M = S.M ∧
      (S.rows e).mstar = S.mst)
    (ij : Finset ℕ × Finset ℕ) (e : LabelStratum S ij) :
    tableRows S ij e = relabelRows (S.rows e) (rowEquiv S h ij e) (slotEquiv S h ij e) := by
  have ht := h.2.2.2.2.2.2.2.2.2 e.1
  unfold tableRows relabelRows
  congr 1
  · funext i
    have hi := (ht.2.2.2.2.1 ((rowEquiv S h ij e).symm i)).1
    simpa only [← rowEquiv_val S h ij e, Equiv.apply_symm_apply] using hi.symm
  · funext i
    have hi := (ht.2.2.2.2.1 ((rowEquiv S h ij e).symm i)).2
    simpa only [← rowEquiv_val S h ij e, Equiv.apply_symm_apply] using hi.symm
  · funext i j
    have hi := (ht.2.2.2.2.2.1 ((rowEquiv S h ij e).symm i)
      ((slotEquiv S h ij e).symm j)).1
    simpa only [← rowEquiv_val S h ij e, ← slotEquiv_val S h ij e,
      Equiv.apply_symm_apply] using hi.symm
  · exact (hr e).1.symm
  · exact (hr e).2.2.symm
  · exact (hr e).2.1.symm

theorem tableFiber_relabel (h : S.MeasurableFamilyLaws)
    (ij : Finset ℕ × Finset ℕ) (e : LabelStratum S ij) :
    tableFiber S ij e = relabelFiber (S.fiber e) (rowEquiv S h ij e) (slotEquiv S h ij e) := by
  have ht := h.2.2.2.2.2.2.2.2.2 e.1
  unfold tableFiber relabelFiber
  congr 1
  · funext i j
    have hi := (ht.2.2.2.2.2.1 ((rowEquiv S h ij e).symm i)
      ((slotEquiv S h ij e).symm j)).2.1
    simpa only [← rowEquiv_val S h ij e, ← slotEquiv_val S h ij e,
      Equiv.apply_symm_apply] using hi.symm
  · funext i j
    have hi := (ht.2.2.2.2.2.1 ((rowEquiv S h ij e).symm i)
      ((slotEquiv S h ij e).symm j)).2.2
    simpa only [← rowEquiv_val S h ij e, ← slotEquiv_val S h ij e,
      Equiv.apply_symm_apply] using hi.symm
  · funext i j
    have hi := ht.2.2.2.2.2.2.1 ((rowEquiv S h ij e).symm i)
      ((rowEquiv S h ij e).symm j)
    simpa only [← rowEquiv_val S h ij e, Equiv.apply_symm_apply] using hi.symm

abbrev LabelFiber (ij : Finset ℕ × Finset ℕ) :=
  {x : S.X // (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)) = ij}

def readStratum (h : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (x : LabelFiber S ij) : SFLean.Surgery.State ij.1 ij.2 S.Path :=
  relabelState (rowEquiv S h ij ⟨S.exposed x.1, x.2⟩)
    (slotEquiv S h ij ⟨S.exposed x.1, x.2⟩) (S.decode x.1)

theorem readStratum_matching (h : S.MeasurableFamilyLaws)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (ij : Finset ℕ × Finset ℕ) (x : LabelFiber S ij) (i : ij.1) :
    ((readStratum S h ij x).matching i).val = S.matchingCode x.1 i := by
  have hc := (h.2.2.2.2.2.2.2.2.2 (S.exposed x.1)).2.2.2.2.2.2.2 (S.decode x.1)
    ((rowEquiv S h ij ⟨S.exposed x.1,x.2⟩).symm i)
  rw [hd] at hc
  have hi : S.rowCode (S.exposed x.1)
      ((rowEquiv S h ij ⟨S.exposed x.1,x.2⟩).symm i) = i := by
    rw [← rowEquiv_val S h ij ⟨S.exposed x.1,x.2⟩, Equiv.apply_symm_apply]
  rw [hi] at hc
  change (slotEquiv S h ij ⟨S.exposed x.1,x.2⟩
    ((S.decode x.1).matching ((rowEquiv S h ij ⟨S.exposed x.1,x.2⟩).symm i))).val = _
  rw [slotEquiv_val]
  exact hc.1.symm

theorem readStratum_paths (h : S.MeasurableFamilyLaws)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (ij : Finset ℕ × Finset ℕ) (x : LabelFiber S ij) (i : ij.1) :
    (readStratum S h ij x).paths i = S.pathsCode x.1 i := by
  have hc := (h.2.2.2.2.2.2.2.2.2 (S.exposed x.1)).2.2.2.2.2.2.2 (S.decode x.1)
    ((rowEquiv S h ij ⟨S.exposed x.1,x.2⟩).symm i)
  rw [hd] at hc
  have hi : S.rowCode (S.exposed x.1)
      ((rowEquiv S h ij ⟨S.exposed x.1,x.2⟩).symm i) = i := by
    rw [← rowEquiv_val S h ij ⟨S.exposed x.1,x.2⟩, Equiv.apply_symm_apply]
  rw [hi] at hc
  exact hc.2.symm

theorem uncode_readStratum (h : S.MeasurableFamilyLaws)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (ij : Finset ℕ × Finset ℕ) (x : LabelFiber S ij) :
    uncode S h ij (⟨S.exposed x.1,x.2⟩, readStratum S h ij x) = x.1 := by
  have he : relabelState (rowEquiv S h ij ⟨S.exposed x.1,x.2⟩).symm
      (slotEquiv S h ij ⟨S.exposed x.1,x.2⟩).symm (readStratum S h ij x) =
      S.decode x.1 := by
    change SFLean.Surgery.State.mk _ _ = SFLean.Surgery.State.mk _ _
    congr 1
    · ext i
      simp [readStratum, relabelState, relabelMatching]
    · funext i
      simp [readStratum, relabelState, Function.comp_def]
  change S.embed _ _ = _
  rw [he, hd]

theorem measurable_readStratum (h : S.MeasurableFamilyLaws)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (ij : Finset ℕ × Finset ℕ) : Measurable (readStratum S h ij) := by
  let : MeasurableSpace (ij.1 ≃ ij.2) := ⊤
  apply measurable_comap_iff.mpr
  apply Measurable.prodMk
  · apply measurable_to_countable'
    intro τ
    have he : {x : LabelFiber S ij | (readStratum S h ij x).matching = τ} =
        ⋂ i : ij.1, {x | S.matchingCode x.1 i = (τ i).val} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hx i
        rw [← readStratum_matching S h hd, hx]
      · intro hx
        ext i
        rw [readStratum_matching S h hd]
        exact hx i
    change MeasurableSet {x : LabelFiber S ij | (readStratum S h ij x).matching = τ}
    rw [he]
    exact MeasurableSet.iInter fun i : ij.1 =>
      measurableSet_eq_fun ((h.2.2.2.2.2.2.2.1 i).comp measurable_subtype_coe) measurable_const
  · apply measurable_pi_lambda
    intro i
    have he : (fun x : LabelFiber S ij => (readStratum S h ij x).paths i) =
        (fun x => S.pathsCode x.1 i) := funext fun x => readStratum_paths S h hd ij x i
    rw [he]
    exact (h.2.2.2.2.2.2.2.2.1 i).comp measurable_subtype_coe

theorem measurable_on_labelStrata {Y : Type*} [MeasurableSpace Y]
    (h : S.MeasurableFamilyLaws) (hexp : Measurable S.exposed)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    {f : S.Skel × S.X → Y}
    (hf : ∀ ij : Finset ℕ × Finset ℕ,
      Measurable (fun z : S.Skel × (LabelStratum S ij ×
          SFLean.Surgery.State ij.1 ij.2 S.Path) => f (z.1, uncode S h ij z.2))) :
    Measurable f := by
  apply SFLean.Full.W.SGW021.measurable_of_countable_fibers
    (fun z : S.Skel × S.X => (S.rowLabels (S.exposed z.2), S.slotLabels (S.exposed z.2)))
  · intro ij
    exact measurableSet_eq_fun
      (((h.1.prodMk h.2.1).comp hexp).comp measurable_snd) measurable_const
  · intro ij
    have hm : Measurable (fun z : {z : S.Skel × S.X //
        (S.rowLabels (S.exposed z.2), S.slotLabels (S.exposed z.2)) = ij} =>
        (z.1.1, ((⟨S.exposed z.1.2,z.2⟩ : LabelStratum S ij),
          readStratum S h ij ⟨z.1.2,z.2⟩))) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        (((hexp.comp (measurable_snd.comp measurable_subtype_coe)).subtype_mk).prodMk
          ((measurable_readStratum S h hd ij).comp
            ((measurable_snd.comp measurable_subtype_coe).subtype_mk)))
    convert (hf ij).comp hm using 1
    funext z
    exact congrArg (fun x => f (z.1.1,x))
      (uncode_readStratum S h hd ij ⟨z.1.2,z.2⟩).symm

end SFLean.Full.W.LTX074
