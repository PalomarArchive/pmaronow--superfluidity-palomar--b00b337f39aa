module

public import SFLean.Full.Surgery.FoundationNodes

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Classical

namespace SFLean.Full.W.SGW002

/-- The measurable disjoint union agrees with its Borel structure. -/
theorem sigma_borelSpace {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] : BorelSpace (Sigma X) := by
  constructor
  apply le_antisymm
  · intro s hs
    have hparts : ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) :=
      MeasurableSpace.measurableSet_iInf.mp hs
    have hrepr : s = ⋃ i, Sigma.mk i '' (Sigma.mk i ⁻¹' s) := by
      apply Set.Subset.antisymm
      · rintro ⟨i, x⟩ hx
        exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩
      · intro z hz
        obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp hz
        exact hx
    rw [hrepr]
    let : MeasurableSpace (Sigma X) := borel (Sigma X)
    let : BorelSpace (Sigma X) := ⟨rfl⟩
    exact MeasurableSet.iUnion fun i =>
      (Topology.IsEmbedding.sigmaMk.measurableEmbedding
        isClosed_range_sigmaMk.measurableSet).measurableSet_image.mpr (hparts i)
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    exact MeasurableSpace.measurableSet_iInf.mpr fun i =>
      (hs.preimage continuous_sigmaMk).measurableSet

/-- A countable measurable disjoint union of standard Borel spaces. -/
theorem sigma_standardBorel {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] :
    StandardBorelSpace (Sigma X) := by
  let := fun i => upgradeStandardBorel (X i)
  let : BorelSpace (Sigma X) := sigma_borelSpace
  infer_instance

/-- The measurable sum agrees with its Borel structure. -/
theorem sum_borelSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] :
    BorelSpace (X ⊕ Y) := by
  constructor
  apply le_antisymm
  · intro s hs
    have hparts : MeasurableSet (Sum.inl ⁻¹' s) ∧ MeasurableSet (Sum.inr ⁻¹' s) := hs
    have hrepr : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      ext z
      cases z <;> simp
    rw [hrepr]
    let : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
    let : BorelSpace (X ⊕ Y) := ⟨rfl⟩
    exact ((Topology.IsEmbedding.inl.measurableEmbedding
      isClosed_range_inl.measurableSet).measurableSet_image.mpr hparts.1).union
      ((Topology.IsEmbedding.inr.measurableEmbedding
        isClosed_range_inr.measurableSet).measurableSet_image.mpr hparts.2)
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    exact ⟨(hs.preimage continuous_inl).measurableSet,
      (hs.preimage continuous_inr).measurableSet⟩

/-- Adding the specified padding value preserves standard Borelness. -/
theorem sum_standardBorel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] : StandardBorelSpace (X ⊕ Y) := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  let : BorelSpace (X ⊕ Y) := sum_borelSpace
  infer_instance

/-- Pull a standard Borel structure back along a bijection. -/
theorem equiv_comap_standardBorel {X Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] (e : X ≃ Y) :
    @StandardBorelSpace X (MeasurableSpace.comap e inferInstance) := by
  let := upgradeStandardBorel Y
  let : MeasurableSpace X := MeasurableSpace.comap e inferInstance
  let : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  let : BorelSpace X := ⟨by rw [borel_comap, ← BorelSpace.measurable_eq]; rfl⟩
  let : PolishSpace X := e.polishSpace_induced
  infer_instance

/-- A fixed finite matching/path fiber has its prescribed standard Borel structure. -/
theorem fiberState_standardBorel {I J P : Type*} [Finite I] [Finite J]
    [MeasurableSpace P] [StandardBorelSpace P] :
    StandardBorelSpace (SFLean.Surgery.State I J P) := by
  let : MeasurableSpace (I ≃ J) := ⊤
  let e : SFLean.Surgery.State I J P ≃ ((I ≃ J) × (I → P)) :=
    { toFun := fun x => (x.matching, x.paths)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact equiv_comap_standardBorel e

/-- Each inclusion into the measurable disjoint union is measurable. -/
theorem measurable_sigmaMk {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (i : ι) : Measurable (Sigma.mk i : X i → Sigma X) :=
  Measurable.of_le_map (iInf_le _ i)

/-- Measurability on a disjoint union is tested on its individual fibers. -/
theorem measurable_from_sigma {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] {f : Sigma X → Y}
    (hf : ∀ i, Measurable (fun x => f ⟨i, x⟩)) : Measurable f := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun i => hf i hs

/-- The finite label-pair coordinate is measurable. -/
theorem measurable_sigmaFst {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace ι] :
    Measurable (Sigma.fst : Sigma X → ι) :=
  measurable_from_sigma fun _ => measurable_const

/-- The path projection on each fixed fiber is measurable. -/
theorem measurable_fiberPaths {I J P : Type*} [MeasurableSpace P] :
    Measurable (fun x : SFLean.Surgery.State I J P => x.paths) := by
  let : MeasurableSpace (I ≃ J) := ⊤
  exact measurable_snd.comp
    (comap_measurable (fun x : SFLean.Surgery.State I J P => (x.matching, x.paths)))

/-- Any read of the discrete matching coordinate is measurable. -/
theorem measurable_fiberMatching {I J P Y : Type*} [MeasurableSpace P]
    [MeasurableSpace Y] (f : (I ≃ J) → Y) :
    Measurable (fun x : SFLean.Surgery.State I J P => f x.matching) := by
  let : MeasurableSpace (I ≃ J) := ⊤
  exact measurable_from_top.comp
    (measurable_fst.comp
      (comap_measurable (fun x : SFLean.Surgery.State I J P => (x.matching, x.paths))))

/-- Read a path from the finite code, with the specified padding off its row set. -/
def codePath {P : Type} (i : ℕ) (z : SFLean.Full.Surgery.Code P) : Unit ⊕ P :=
  if hi : i ∈ z.1.1 then z.2.paths ⟨i, hi⟩ else Sum.inl ()

/-- Read an original slot label from the finite code, returning zero off its row set. -/
def codeMatching {P : Type} (i : ℕ) (z : SFLean.Full.Surgery.Code P) : ℕ :=
  if hi : i ∈ z.1.1 then z.2.matching ⟨i, hi⟩ else 0

theorem measurable_codePath {P : Type} [MeasurableSpace P] (i : ℕ) :
    Measurable (codePath (P := P) i) := by
  apply measurable_from_sigma
  intro ij
  dsimp only [codePath]
  split_ifs with hi
  · exact (measurable_pi_apply (⟨i, hi⟩ : ij.1)).comp measurable_fiberPaths
  · exact measurable_const

theorem measurable_codeMatching {P : Type} [MeasurableSpace P] (i : ℕ) :
    Measurable (codeMatching (P := P) i) := by
  apply measurable_from_sigma
  intro ij
  dsimp only [codeMatching]
  split_ifs with hi
  · exact measurable_fiberMatching (fun τ : ij.1 ≃ ij.2 => (τ ⟨i, hi⟩).1)
  · exact measurable_const

/-- The countable finite-label code space is standard Borel. -/
theorem code_standardBorel {P : Type} [MeasurableSpace P] [StandardBorelSpace P] :
    StandardBorelSpace (SFLean.Full.Surgery.Code P) := by
  let : StandardBorelSpace (Unit ⊕ P) := sum_standardBorel
  let : ∀ ij : Finset ℕ × Finset ℕ,
      StandardBorelSpace (SFLean.Surgery.State ij.1 ij.2 (Unit ⊕ P)) :=
    fun _ => fiberState_standardBorel
  exact sigma_standardBorel

variable {E C P G : Type} [MeasurableSpace E] [MeasurableSpace P]
  [MeasurableSpace G] [DecidableEq C]
  (D : SFLean.Full.Surgery.Family E C P G)

/-- The agreement between exposed labels and the finite code is measurable. -/
theorem measurableSet_state (hr : Measurable D.rowLabels) (hs : Measurable D.slotLabels) :
    MeasurableSet {z : E × SFLean.Full.Surgery.Code P |
      z.2.1 = (D.rowLabels z.1, D.slotLabels z.1)} :=
  measurableSet_eq_fun (measurable_sigmaFst.comp measurable_snd)
    ((hr.prodMk hs).comp measurable_fst)

theorem state_standardBorel [StandardBorelSpace E] [StandardBorelSpace P]
    (hr : Measurable D.rowLabels) (hs : Measurable D.slotLabels) :
    StandardBorelSpace D.State := by
  let : StandardBorelSpace (SFLean.Full.Surgery.Code P) := code_standardBorel
  exact (measurableSet_state D hr hs).standardBorel

theorem measurable_exposed : Measurable D.exposed :=
  measurable_fst.comp measurable_subtype_coe

theorem measurable_embed (e : E) : Measurable (D.embed e) :=
  (measurable_const.prodMk
    (measurable_sigmaMk (D.rowLabels e, D.slotLabels e))).subtype_mk

/-- The transported path read is the ordinary read of the finite code. -/
theorem pathCode_eq (x : D.State) (i : ℕ) :
    D.pathCode x i = codePath i x.1.2 := by
  rcases x with ⟨⟨e, ⟨ij, y⟩⟩, h⟩
  dsimp at h
  cases h
  rfl

/-- The transported matching read retains the original slot label. -/
theorem matchingCode_eq (x : D.State) (i : ℕ) :
    D.matchingCode x i = codeMatching i x.1.2 := by
  rcases x with ⟨⟨e, ⟨ij, y⟩⟩, h⟩
  dsimp at h
  cases h
  rfl

theorem measurable_pathCode (i : ℕ) : Measurable (fun x => D.pathCode x i) := by
  have h : Measurable (fun x : D.State => codePath i x.1.2) :=
    (measurable_codePath (P := P) i).comp (measurable_snd.comp measurable_subtype_coe)
  have heq : (fun x => D.pathCode x i) = (fun x : D.State => codePath i x.1.2) :=
    funext fun x => pathCode_eq D x i
  rw [heq]
  exact h

theorem measurable_matchingCode (i : ℕ) : Measurable (fun x => D.matchingCode x i) := by
  have h : Measurable (fun x : D.State => codeMatching i x.1.2) :=
    (measurable_codeMatching (P := P) i).comp (measurable_snd.comp measurable_subtype_coe)
  have heq : (fun x => D.matchingCode x i) = (fun x : D.State => codeMatching i x.1.2) :=
    funext fun x => matchingCode_eq D x i
  rw [heq]
  exact h

/-- The frozen global-state coding node, with its original input predicate. -/
theorem StateCodingStatement_holds [MeasurableSpace (Finset C)] :
    SFLean.Full.Surgery.Family.StateCodingStatement D := by
  intro hD
  rcases hD with ⟨hE, hP, _, _, _, _, _, hr, hs, _⟩
  let : StandardBorelSpace E := hE
  let : StandardBorelSpace P := hP
  exact ⟨state_standardBorel D hr hs, measurable_exposed D, measurable_embed D,
    measurable_matchingCode D, measurable_pathCode D⟩

end SFLean.Full.W.SGW002
