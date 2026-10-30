module

public import SFLean.W.LTX074.Relabel
public import SFLean.W.SGW002.StateCoding
public import SFLean.W.SGW021.Strata

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.LTX074

def labelEquiv {I : Type} [Fintype I] (f : I → ℕ) (L : Finset ℕ)
    (hf : Function.Injective f) (hL : Finset.univ.image f = L) : I ≃ L :=
  Equiv.ofBijective (fun i => ⟨f i, by rw [← hL]; exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), by
      intro n
      have hn : n.1 ∈ Finset.univ.image f := by rw [hL]; exact n.2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hn
      exact ⟨i, Subtype.ext hi⟩⟩

variable (S : SFLean.SkeletonB.SurgeryModel)

abbrev LabelStratum (ij : Finset ℕ × Finset ℕ) :=
  {e : S.Exp // (S.rowLabels e, S.slotLabels e) = ij}

def rowEquiv (h : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (e : LabelStratum S ij) : S.I e.1 ≃ ij.1 :=
  labelEquiv (S.rowCode e.1) ij.1
    ((h.2.2.2.2.2.2.2.2.2 e.1).1)
    (by rw [← congrArg Prod.fst e.2]; exact (h.2.2.2.2.2.2.2.2.2 e.1).2.2.1)

def slotEquiv (h : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (e : LabelStratum S ij) : S.J e.1 ≃ ij.2 :=
  labelEquiv (S.slotCode e.1) ij.2
    ((h.2.2.2.2.2.2.2.2.2 e.1).2.1)
    (by rw [← congrArg Prod.snd e.2]; exact (h.2.2.2.2.2.2.2.2.2 e.1).2.2.2.1)

theorem rowEquiv_val (h : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (e : LabelStratum S ij) (i : S.I e.1) :
    (rowEquiv S h ij e i).val = S.rowCode e.1 i := rfl

theorem slotEquiv_val (h : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (e : LabelStratum S ij) (i : S.J e.1) :
    (slotEquiv S h ij e i).val = S.slotCode e.1 i := rfl

def tableRows (ij : Finset ℕ × Finset ℕ) (e : S.Exp) :
    SFLean.Surgery.RowData ij.1 ij.2 S.Cell ℕ where
  anch i := S.codedAnchor e i
  grp i := S.codedGroup e i
  A i j := S.codedAccess e i j
  Λact := S.active
  mstar := S.mst
  M := S.M

def tableFiber (ij : Finset ℕ × Finset ℕ) (e : S.Exp) :
    SFLean.Surgery.Fiber ij.1 ij.2 S.Path where
  K i j := S.codedKernel ((e,i),j)
  permitted i j := S.codedPermitted e i j
  ok i k := S.codedCheck e i k

def uncode (h : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (z : LabelStratum S ij × SFLean.Surgery.State ij.1 ij.2 S.Path) : S.X :=
  S.embed z.1.1
    (relabelState (rowEquiv S h ij z.1).symm (slotEquiv S h ij z.1).symm z.2)

theorem uncode_exposed (h : S.MeasurableFamilyLaws)
    (he : ∀ e y, S.exposed (S.embed e y) = e) (ij : Finset ℕ × Finset ℕ)
    (z : LabelStratum S ij × SFLean.Surgery.State ij.1 ij.2 S.Path) :
    S.exposed (uncode S h ij z) = z.1.1 := he _ _

theorem uncode_matching (h : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (z : LabelStratum S ij × SFLean.Surgery.State ij.1 ij.2 S.Path) (i : ij.1) :
    S.matchingCode (uncode S h ij z) i = (z.2.matching i).val := by
  have hc := (h.2.2.2.2.2.2.2.2.2 z.1.1).2.2.2.2.2.2.2
    (relabelState (rowEquiv S h ij z.1).symm (slotEquiv S h ij z.1).symm z.2)
    ((rowEquiv S h ij z.1).symm i)
  have hi : S.rowCode z.1.1 ((rowEquiv S h ij z.1).symm i) = i := by
    rw [← rowEquiv_val S h ij z.1, Equiv.apply_symm_apply]
  rw [hi] at hc
  change S.matchingCode (S.embed _ _) _ = _
  rw [hc.1]
  change S.slotCode z.1.1
    ((slotEquiv S h ij z.1).symm (z.2.matching
      ((rowEquiv S h ij z.1) ((rowEquiv S h ij z.1).symm i)))) = _
  rw [Equiv.apply_symm_apply, ← slotEquiv_val S h ij z.1, Equiv.apply_symm_apply]

theorem uncode_paths (h : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (z : LabelStratum S ij × SFLean.Surgery.State ij.1 ij.2 S.Path) (i : ij.1) :
    S.pathsCode (uncode S h ij z) i = z.2.paths i := by
  have hc := (h.2.2.2.2.2.2.2.2.2 z.1.1).2.2.2.2.2.2.2
    (relabelState (rowEquiv S h ij z.1).symm (slotEquiv S h ij z.1).symm z.2)
    ((rowEquiv S h ij z.1).symm i)
  have hi : S.rowCode z.1.1 ((rowEquiv S h ij z.1).symm i) = i := by
    rw [← rowEquiv_val S h ij z.1, Equiv.apply_symm_apply]
  rw [hi] at hc
  change S.pathsCode (S.embed _ _) _ = _
  rw [hc.2]
  exact congrArg z.2.paths ((rowEquiv S h ij z.1).apply_symm_apply i)

def globalCode (x : S.X) : S.Exp × ((ℕ → ℕ) × (ℕ → Unit ⊕ S.Path)) :=
  (S.exposed x,
    (fun i => if i ∈ S.rowLabels (S.exposed x) then S.matchingCode x i else 0),
    fun i => if i ∈ S.rowLabels (S.exposed x) then Sum.inr (S.pathsCode x i) else Sum.inl ())

theorem measurable_globalCode (h : S.MeasurableFamilyLaws) (he : Measurable S.exposed) :
    Measurable (globalCode S) := by
  apply he.prodMk
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro i
    exact (h.2.2.2.2.2.2.2.1 i).ite
      ((h.1.comp he) (Set.to_countable {L : Finset ℕ | i ∈ L}).measurableSet)
      measurable_const
  · apply measurable_pi_lambda
    intro i
    exact (measurable_inr.comp (h.2.2.2.2.2.2.2.2.1 i)).ite
      ((h.1.comp he) (Set.to_countable {L : Finset ℕ | i ∈ L}).measurableSet)
      measurable_const

theorem embed_coordinates_injective (h : S.MeasurableFamilyLaws)
    (e e' : S.Exp) (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path)
    (z : SFLean.Surgery.State (S.I e') (S.J e') S.Path) (he : e = e')
    (hc : ∀ i ∈ S.rowLabels e,
      S.matchingCode (S.embed e y) i = S.matchingCode (S.embed e' z) i ∧
      S.pathsCode (S.embed e y) i = S.pathsCode (S.embed e' z) i) :
    S.embed e y = S.embed e' z := by
  subst e'
  have ht := h.2.2.2.2.2.2.2.2.2 e
  have hi (i : S.I e) : S.rowCode e i ∈ S.rowLabels e := by
    rw [← ht.2.2.1]
    exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩
  have hm : y.matching = z.matching := by
    ext i
    apply ht.2.1
    rw [← (ht.2.2.2.2.2.2.2 y i).1, ← (ht.2.2.2.2.2.2.2 z i).1]
    exact (hc _ (hi i)).1
  have hp : y.paths = z.paths := by
    funext i
    rw [← (ht.2.2.2.2.2.2.2 y i).2, ← (ht.2.2.2.2.2.2.2 z i).2]
    exact (hc _ (hi i)).2
  have hyz : y = z := by
    cases y
    cases z
    cases hm
    cases hp
    rfl
  exact congrArg (S.embed e) hyz

theorem globalCode_injective (h : S.MeasurableFamilyLaws)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x) :
    Function.Injective (globalCode S) := by
  intro x y hxy
  have he := congrArg Prod.fst hxy
  change S.exposed x = S.exposed y at he
  have hcoords (i : ℕ) (hi : i ∈ S.rowLabels (S.exposed x)) :
      S.matchingCode x i = S.matchingCode y i ∧ S.pathsCode x i = S.pathsCode y i := by
    have hm := congrArg (fun z => z.2.1 i) hxy
    have hp := congrArg (fun z => z.2.2 i) hxy
    simpa only [globalCode, ← he, hi, if_true, Sum.inr.injEq] using And.intro hm hp
  have hs := embed_coordinates_injective S h _ _ (S.decode x) (S.decode y) he
    (by simpa only [hd] using hcoords)
  simpa only [hd] using hs

theorem measurable_uncode (h : S.MeasurableFamilyLaws)
    [StandardBorelSpace S.X] [StandardBorelSpace S.Exp] [StandardBorelSpace S.Path]
    (he : Measurable S.exposed)
    (hexp : ∀ e y, S.exposed (S.embed e y) = e)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (ij : Finset ℕ × Finset ℕ) : Measurable (uncode S h ij) := by
  letI : StandardBorelSpace (Unit ⊕ S.Path) := SFLean.Full.W.SGW002.sum_standardBorel
  apply ((measurable_globalCode S h he).measurableEmbedding
    (globalCode_injective S h hd)).measurable_comp_iff.mp
  change Measurable (fun z => globalCode S (uncode S h ij z))
  have heq : (fun z => globalCode S (uncode S h ij z)) =
      (fun z : LabelStratum S ij × SFLean.Surgery.State ij.1 ij.2 S.Path =>
        (z.1.1,
          (fun i => if hi : i ∈ ij.1 then (z.2.matching ⟨i,hi⟩).val else 0),
          fun i => if hi : i ∈ ij.1 then Sum.inr (z.2.paths ⟨i,hi⟩) else Sum.inl ())) := by
    funext z
    apply Prod.ext (uncode_exposed S h hexp ij z)
    apply Prod.ext <;> funext i
    all_goals dsimp only [globalCode]
    all_goals rw [uncode_exposed S h hexp ij z,
      show S.rowLabels z.1.1 = ij.1 from congrArg Prod.fst z.1.2]
    · split_ifs with hi
      · exact uncode_matching S h ij z ⟨i,hi⟩
      · rfl
    · split_ifs with hi
      · exact congrArg Sum.inr (uncode_paths S h ij z ⟨i,hi⟩)
      · rfl
  rw [heq]
  apply (measurable_subtype_coe.comp measurable_fst).prodMk
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro i
    split_ifs
    · exact (SFLean.Full.W.SGW002.measurable_fiberMatching
        (fun τ : ij.1 ≃ ij.2 => (τ ⟨i,‹i ∈ ij.1›⟩).val)).comp measurable_snd
    · exact measurable_const
  · apply measurable_pi_lambda
    intro i
    split_ifs
    · exact measurable_inr.comp
        (((measurable_pi_apply (⟨i,‹i ∈ ij.1›⟩ : ij.1)).comp
          SFLean.Surgery.B14.measurable_paths).comp measurable_snd)
    · exact measurable_const

end SFLean.Full.W.LTX074
