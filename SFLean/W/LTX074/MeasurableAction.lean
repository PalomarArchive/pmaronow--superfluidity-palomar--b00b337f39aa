module

public import SFLean.W.LTX074.Action

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.LTX074

variable (S : SFLean.SkeletonB.SurgeryModel)

abbrev RowTables (ij : Finset ℕ × Finset ℕ) (C : Type) :=
  (ij.1 → C) × (ij.1 → ℕ) × (ij.1 → ij.2 → Bool)

def rowTables (ij : Finset ℕ × Finset ℕ) (e : S.Exp) : RowTables ij S.Cell :=
  (fun i => S.codedAnchor e i, (fun i => S.codedGroup e i), fun i j => S.codedAccess e i j)

def rowsFromTables (ij : Finset ℕ × Finset ℕ) (t : RowTables ij S.Cell) :
    SFLean.Surgery.RowData ij.1 ij.2 S.Cell ℕ where
  anch := t.1
  grp := t.2.1
  A := t.2.2
  Λact := S.active
  mstar := S.mst
  M := S.M

theorem measurableSet_rowTables (h : S.MeasurableFamilyLaws)
    (ij : Finset ℕ × Finset ℕ) (t : RowTables ij S.Cell) :
    MeasurableSet {e | rowTables S ij e = t} := by
  have he : {e | rowTables S ij e = t} =
      {e | ∀ i : ij.1, S.codedAnchor e i = t.1 i} ∩
        ({e | ∀ i : ij.1, S.codedGroup e i = t.2.1 i} ∩
          {e | ∀ (i : ij.1) (j : ij.2), S.codedAccess e i j = t.2.2 i j}) := by
    ext e
    simp [rowTables, Prod.ext_iff, funext_iff]
  rw [he]
  simp only [Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i : ij.1 => h.2.2.2.1 i (t.1 i)).inter
    ((MeasurableSet.iInter fun i : ij.1 =>
      measurableSet_eq_fun (h.2.2.1 i) measurable_const).inter
      (MeasurableSet.iInter fun i : ij.1 => MeasurableSet.iInter fun j : ij.2 =>
        measurableSet_eq_fun (h.2.2.2.2.1 i j) measurable_const))

theorem measurable_acceptedAct (hmatching : S.MatchingLaws)
    (hd : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    (hroute : ∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ})
    (B : Set S.Exp) (hB : MeasurableSet B)
    (hgood : ∀ e ∈ B, SFLean.Surgery.FiberLaws (S.fiber e))
    (a : ℕ) (f : S.X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : S.Skel × S.X => acceptedAct S B a z.1 z.2 f) := by
  rcases hmatching with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  letI := hC
  letI := hE
  letI := hX
  letI := hP
  have hr : ∀ e, (S.rows e).Λact = S.active ∧ (S.rows e).M = S.M ∧
      (S.rows e).mstar = S.mst := fun e => ⟨(hrows e).1,(hrows e).2.1,(hrows e).2.2.1⟩
  have hemb : ∀ e, Measurable (S.embed e) := fun e => (hrows e).2.2.2.2.2.1
  have he : ∀ e y, S.exposed (S.embed e y) = e := fun e => (hrows e).2.2.2.2.2.2.1
  have hi : ∀ e, Function.Injective (S.embed e) := fun e => (hrows e).2.2.2.2.2.2.2.2
  have hfinite : ∀ e i j, IsFiniteMeasure ((S.fiber e).K i j) := fun e => (hlaws e).2.1
  have hlocal := measurable_tableAction S hMF hexp he hd hfinite hroute
  apply measurable_on_labelStrata S hMF hexp hd
  intro ij
  have ht := SFLean.Full.W.SGW021.measurable_countable_selection
    (X := S.Skel × (LabelStratum S ij × SFLean.Surgery.State ij.1 ij.2 S.Path))
    (Y := ℝ≥0∞) (T := RowTables ij S.Cell)
    (fun z => rowTables S ij z.2.1.1)
    (fun t => (measurableSet_rowTables S hMF ij t).preimage
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)))
    (fun t => tableAction S hMF ij (rowsFromTables S ij t) a f)
    (fun t => hlocal ij (rowsFromTables S ij t) a f hf)
  have hb : MeasurableSet {z : S.Skel × (LabelStratum S ij ×
      SFLean.Surgery.State ij.1 ij.2 S.Path) | z.2.1.1 ∈ B} :=
    hB.preimage (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
  have heq : (fun z : S.Skel × (LabelStratum S ij ×
        SFLean.Surgery.State ij.1 ij.2 S.Path) =>
        acceptedAct S B a z.1 (uncode S hMF ij z.2) f) =
      (fun z => if z.2.1.1 ∈ B then
        tableAction S hMF ij (rowsFromTables S ij (rowTables S ij z.2.1.1)) a f z else 0) := by
    funext z
    exact acceptedAct_stratum S hMF hr he hi hd B hgood a z.1 f hf hemb ij z.2.1 z.2.2
  change Measurable (fun z : S.Skel × (LabelStratum S ij ×
      SFLean.Surgery.State ij.1 ij.2 S.Path) =>
    acceptedAct S B a z.1 (uncode S hMF ij z.2) f)
  rw [heq]
  exact ht.ite hb measurable_const

end SFLean.Full.W.LTX074
