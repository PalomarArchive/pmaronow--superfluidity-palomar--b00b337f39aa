module

public import SFLean.Full.Surgery.KernelNodes

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW021

theorem measurable_of_countable_fibers
    {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable T]
    (c : X → T) (hc : ∀ t, MeasurableSet {x | c x = t})
    {f : X → Y} (hf : ∀ t, Measurable (fun x : {x // c x = t} => f x)) :
    Measurable f := by
  intro s hs
  have he : f ⁻¹' s = ⋃ t, Subtype.val '' ((fun x : {x // c x = t} => f x) ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun h => ⟨c x, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  rw [he]
  exact MeasurableSet.iUnion fun t => (hc t).subtype_image (hf t hs)

theorem measurable_countable_selection
    {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable T]
    (c : X → T) (hc : ∀ t, MeasurableSet {x | c x = t})
    (f : T → X → Y) (hf : ∀ t, Measurable (f t)) :
    Measurable (fun x => f (c x) x) := by
  apply measurable_of_countable_fibers c hc
  intro t
  convert (hf t).comp measurable_subtype_coe using 1
  funext x
  exact congrArg (fun t => f t x.1) x.2

theorem measurableSet_matching {I J Q : Type*} [MeasurableSpace Q]
    (τ : I ≃ J) : MeasurableSet {x : SFLean.Surgery.State I J Q | x.matching = τ} := by
  let : MeasurableSpace (I ≃ J) := ⊤
  exact (measurable_fst.comp (comap_measurable
    (fun x : SFLean.Surgery.State I J Q => (x.matching, x.paths))))
      (measurableSet_singleton τ)

variable {E C P G : Type} [MeasurableSpace E] [MeasurableSpace P]
  [MeasurableSpace G] [DecidableEq C] [MeasurableSpace (Finset C)]
  (D : SFLean.Full.Surgery.Family E C P G)

def stratumEmbed (ij : Finset ℕ × Finset ℕ)
    (z : D.Stratum ij × SFLean.Surgery.State ij.1 ij.2 (Unit ⊕ P)) : D.State :=
  ⟨(z.1.1, ⟨ij, z.2⟩), z.1.2.symm⟩

theorem measurable_stratumEmbed (ij : Finset ℕ × Finset ℕ) :
    Measurable (stratumEmbed D ij) := by
  apply Measurable.subtype_mk
  apply Measurable.prodMk
  · exact measurable_subtype_coe.comp measurable_fst
  · apply Measurable.comp _ measurable_snd
    intro s hs
    exact (MeasurableSpace.measurableSet_iInf.mp hs) ij

abbrev LabelFiber (ij : Finset ℕ × Finset ℕ) :=
  {x : D.State // (D.rowLabels (D.exposed x), D.slotLabels (D.exposed x)) = ij}

def stratumRead (ij : Finset ℕ × Finset ℕ) (x : LabelFiber D ij) :
    SFLean.Surgery.State ij.1 ij.2 (Unit ⊕ P) :=
  Eq.mp (congrArg (fun kl : Finset ℕ × Finset ℕ =>
    SFLean.Surgery.State kl.1 kl.2 (Unit ⊕ P)) x.2) (D.decode x.1)

theorem stratumRead_paths (ij : Finset ℕ × Finset ℕ) (x : LabelFiber D ij)
    (i : ij.1) : (stratumRead D ij x).paths i = D.pathCode x.1 i := by
  rcases x with ⟨⟨⟨e, ⟨kl, y⟩⟩, h⟩, hx⟩
  dsimp [SFLean.Full.Surgery.Family.exposed] at h hx
  cases h
  cases hx
  simp [stratumRead, SFLean.Full.Surgery.Family.decode,
    SFLean.Full.Surgery.Family.pathCode, SFLean.Full.Surgery.Family.exposed]
  rfl

theorem stratumRead_matching (ij : Finset ℕ × Finset ℕ) (x : LabelFiber D ij)
    (i : ij.1) : ((stratumRead D ij x).matching i : ℕ) = D.matchingCode x.1 i := by
  rcases x with ⟨⟨⟨e, ⟨kl, y⟩⟩, h⟩, hx⟩
  dsimp [SFLean.Full.Surgery.Family.exposed] at h hx
  cases h
  cases hx
  simp [stratumRead, SFLean.Full.Surgery.Family.decode,
    SFLean.Full.Surgery.Family.matchingCode, SFLean.Full.Surgery.Family.exposed]
  rfl

theorem stratumEmbed_read (ij : Finset ℕ × Finset ℕ) (x : LabelFiber D ij) :
    stratumEmbed D ij (⟨D.exposed x.1, x.2⟩, stratumRead D ij x) = x.1 := by
  rcases x with ⟨⟨⟨e, ⟨kl, y⟩⟩, h⟩, hx⟩
  dsimp [SFLean.Full.Surgery.Family.exposed] at h hx
  cases h
  cases hx
  rfl

theorem measurable_stratumRead (hc : D.CodingHolds) (ij : Finset ℕ × Finset ℕ) :
    Measurable (stratumRead D ij) := by
  let : MeasurableSpace (ij.1 ≃ ij.2) := ⊤
  apply measurable_comap_iff.mpr
  apply Measurable.prodMk
  · apply measurable_to_countable'
    intro τ
    have he : {x : LabelFiber D ij | (stratumRead D ij x).matching = τ} =
        ⋂ i : ij.1, {x | D.matchingCode x.1 i = (τ i : ℕ)} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h i
        rw [← stratumRead_matching, h]
      · intro h
        apply Equiv.ext
        intro i
        apply Subtype.ext
        rw [stratumRead_matching]
        exact h i
    change MeasurableSet {x : LabelFiber D ij | (stratumRead D ij x).matching = τ}
    rw [he]
    exact
      (MeasurableSet.iInter fun i : ij.1 =>
        measurableSet_eq_fun ((hc.2.2.2.1 i).comp measurable_subtype_coe) measurable_const)
  · apply measurable_pi_lambda
    intro i
    have he : (fun x : LabelFiber D ij => (stratumRead D ij x).paths i) =
        (fun x : LabelFiber D ij => D.pathCode x.1 i) :=
      funext fun x => stratumRead_paths D ij x i
    rw [he]
    exact (hc.2.2.2.2 i).comp measurable_subtype_coe

theorem measurable_on_strata {Y : Type*} [MeasurableSpace Y]
    (hrow : Measurable D.rowLabels) (hslot : Measurable D.slotLabels)
    (hc : D.CodingHolds) {f : G × D.State → Y}
    (hf : ∀ ij : Finset ℕ × Finset ℕ,
      Measurable (fun z : G × (D.Stratum ij ×
          SFLean.Surgery.State ij.1 ij.2 (Unit ⊕ P)) =>
        f (z.1, stratumEmbed D ij z.2))) : Measurable f := by
  apply measurable_of_countable_fibers
    (fun z : G × D.State =>
      (D.rowLabels (D.exposed z.2), D.slotLabels (D.exposed z.2)))
  · intro ij
    exact measurableSet_eq_fun
      (((hrow.prodMk hslot).comp hc.2.1).comp measurable_snd) measurable_const
  · intro ij
    have hm : Measurable (fun z : {z : G × D.State //
        (D.rowLabels (D.exposed z.2), D.slotLabels (D.exposed z.2)) = ij} =>
        (z.1.1, ((⟨D.exposed z.1.2, z.2⟩ : D.Stratum ij),
          stratumRead D ij ⟨z.1.2, z.2⟩))) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        (((hc.2.1.comp (measurable_snd.comp measurable_subtype_coe)).subtype_mk).prodMk
          ((measurable_stratumRead D hc ij).comp
            ((measurable_snd.comp measurable_subtype_coe).subtype_mk)))
    convert (hf ij).comp hm using 1
    funext z
    exact congrArg (fun x => f (z.1.1, x))
      (stratumEmbed_read D ij ⟨z.1.2, z.2⟩).symm

end SFLean.Full.W.SGW021
