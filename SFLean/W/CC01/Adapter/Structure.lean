module

public import SFLean.W.CC01.Adapter.Model
public import SFLean.W.F2LTO025.Transport
public import SFLean.W.F2LTO025.Fibers
public import SFLean.W.F2LTO026.Global
public import SFLean.W.LTX024.ConditionalKernel
public import SFLean.W.LTX021.Matching
public import SFLean.W.RTW001.MetricDictionary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Adapter.Complete
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem geometry (p : SlabParams) (hK : 3 ≤ p.K.val) :
    SFLean.Surgery.GeomLaws (SFLean.Full.Routes.surgeryGeom p.K.val) := by
  let f := SFLean.Full.Routes.cellEquiv p.K.val
  have hd := fun x y => (SFLean.Full.W.RTW001.MetricDictionaryStatement_holds.2 p.K.val hK x y).1
  have hf := fun x y => (SFLean.Full.W.RTW001.MetricDictionaryStatement_holds.2 p.K.val hK x y).2
  obtain ⟨h0, hsym, htri, hface, hfsym, hsep⟩ := SFLean.Surgery.torus_cell_geom_laws p.K.val hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hd x x).trans (h0 (f x))
  · intro x y
    exact (hd x y).trans ((hsym (f x) (f y)).trans (hd y x).symm)
  · intro x y z
    change SFLean.Full.Routes.dist x z ≤ SFLean.Full.Routes.dist x y + SFLean.Full.Routes.dist y z
    rw [hd x z, hd x y, hd y z]
    exact htri (f x) (f y) (f z)
  · intro x y h
    exact (hd x y).trans (hface (f x) (f y) ((hf x y).1 h))
  · intro x y h
    exact (hf y x).2 (hfsym (f x) (f y) ((hf x y).1 h))
  · intro x y
    exact (congrArg (fun n => n = 0) (hd x y)).to_iff.trans
      ((hsep (f x) (f y)).trans f.injective.eq_iff)

theorem concrete_geometry (p : SlabParams) (v w : Cell p) :
    (SFLean.Full.Routes.surgeryGeom p.K.val).dist (originalCellEquiv p v) (originalCellEquiv p w) =
      cellDist p v w ∧
    ((SFLean.Full.Routes.surgeryGeom p.K.val).face (originalCellEquiv p v) (originalCellEquiv p w) ↔
      face p v w) := by
  letI : NeZero p.K.val := ⟨p.K.ne_zero⟩
  have hcoord (j : Fin 3) : SFLean.Full.Routes.coordDist (routeCell p v) (routeCell p w) j =
      min (Nat.dist (v j).val (w j).val) (p.K.val - Nat.dist (v j).val (w j).val) := by
    have h := SFLean.Full.W.RTW001.coordDist_eq_minAbs (routeCell p v) (routeCell p w) j
    rw [h]
    exact SFLean.Full.W.F2LTO026.cyclic_distance p.K.val (v j) (w j)
  constructor
  · change Finset.univ.sup (fun j : Fin 3 => SFLean.Full.Routes.coordDist (routeCell p v) (routeCell p w) j) =
      Finset.univ.sup (fun j : Fin 3 => min (Nat.dist (v j).val (w j).val)
        (p.K.val - Nat.dist (v j).val (w j).val))
    exact Finset.sup_congr rfl (fun j _ => hcoord j)
  · change (∃ j, SFLean.Full.Routes.coordDist (routeCell p v) (routeCell p w) j = 1 ∧
        ∀ k, k ≠ j → ((v k).val : ZMod p.K.val) = ((w k).val : ZMod p.K.val)) ↔ _
    have hcast (k : Fin 3) : ((v k).val : ZMod p.K.val) = ((w k).val : ZMod p.K.val) ↔ v k = w k := by
      constructor
      · intro he
        apply Fin.ext
        have hh := congrArg ZMod.val he
        simpa only [ZMod.val_natCast_of_lt (v k).isLt, ZMod.val_natCast_of_lt (w k).isLt] using hh
      · rintro he
        rw [he]
    simp only [face, hcoord, hcast]

theorem cellRows_card (c : Choices) (p : SlabParams) (hs : standing p)
    (e : Marked p ≃ᵐ Coordinates p) (E : Exposed p) (a : ℕ) (v : Cell p) :
    (SFLean.Surgery.cellRows ((seed c p hs e).rows E) a (originalCellEquiv p v)).card =
      ((rowSet p E).filter (fun i => anchor p E i = v ∧ groupIndex p E i = a)).card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    have hh : originalCellEquiv p (anchor p E i.val) = originalCellEquiv p v ∧
        groupIndex p E i.val = a := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨i.property, (originalCellEquiv p).injective hh.1, hh.2⟩
  · intro i hi j hj he
    exact Subtype.ext he
  · intro i hi
    obtain ⟨hir, hiv, hig⟩ := Finset.mem_filter.mp hi
    refine ⟨⟨i, hir⟩, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, congrArg (originalCellEquiv p) hiv, hig⟩

theorem row_laws (c : Choices) (hc : PreparedV2 c) (p : SlabParams) (hs : standing p)
    (e : Marked p ≃ᵐ Coordinates p) (E : Exposed p) :
    SFLean.Surgery.RowLaws ((seed c p hs e).rows E) := by
  refine ⟨SFLean.Full.W.F2LTO025.threshold_ge_four c hc, hs.2.2.2.2.2.2.2.2.2, ?_⟩
  intro a v
  obtain ⟨w, rfl⟩ := (originalCellEquiv p).surjective v
  rw [cellRows_card]
  exact group_budget p hs.2.2.2.2.2.2.2.2.2 E a w

theorem conditional_markov (p : SlabParams) (hs : standing p) :
    ProbabilityTheory.IsMarkovKernel (conditionalKernel p) :=
  (SFLean.Full.W.LTX024.ConditionalKernelStatement_holds
    SFLean.Full.W.LTX021.MatchingKernelBorelStatement_holds
    SFLean.Full.W.LTX009.HalfEventsBorelStatement_holds
    SFLean.Full.W.LTX012.ExposureBorelStatement_holds p hs).2

theorem structural (c : Choices) (hc : PreparedV2 c) (p : SlabParams) (hs : standing p)
    (e : Marked p ≃ᵐ Coordinates p) : StructuralMatchingV2 (seed c p hs e) := by
  letI : Countable (LabelList p) := SFLean.Full.W.LTX012.labelList_countable p
  letI : StandardBorelSpace (LabelList p) := inferInstance
  letI : Fact (0 < (side p).val) := ⟨(side p).property⟩
  letI : BorelSpace (AddCircle (side p).val) := inferInstance
  letI : PolishSpace (AddCircle (side p).val) := inferInstance
  letI : StandardBorelSpace (SFLean.Full.Defs.Paths.Configuration p.N (side p)) := inferInstance
  letI : StandardBorelSpace (Cuts p) := inferInstance
  letI : StandardBorelSpace (RowPath p) := inferInstance
  letI : StandardBorelSpace (Unit ⊕ (Row p × RowPath p)) := SFLean.Full.W.SGW002.sum_standardBorel
  letI : StandardBorelSpace (Coordinates p) := coordinates_standardBorel p
  letI := conditional_markov p hs
  refine ⟨rfl, (inferInstance : Countable (SFLean.Full.Routes.Cell p.K.val)),
    (inferInstance : StandardBorelSpace (Exposed p)),
    (inferInstance : StandardBorelSpace (Coordinates p)),
    (inferInstance : StandardBorelSpace (RowPath p)),
    measurable_fst.comp measurable_subtype_coe,
    ProbabilityTheory.Kernel.IsMarkovKernel.map _ e.measurable,
    geometry p (by have := hs.2.2.1; omega), ?_, ?_⟩
  · intro E
    change Exposed p at E
    refine ⟨⟨labelEquiv p E⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact SFLean.Full.W.LTX021.rowKernel_finite p hs E i.val j.val
    · intro i j
      exact ((SFLean.Full.W.LTX009.HalfEventsBorelStatement_holds p hs).2.2 i.val j.val).preimage
        (measurable_const.prodMk measurable_id)
    · intro i j
      have hperm := ((SFLean.Full.W.LTX009.HalfEventsBorelStatement_holds p hs).2.2 i.val j.val).preimage
        ((measurable_const (a := E)).prodMk measurable_id)
      change MeasurableSet (permitted p E i.val j.val) at hperm
      change (rowKernel p E i.val j.val) (permitted p E i.val j.val)ᶜ = 0
      rw [rowKernel, Measure.restrict_apply hperm.compl]
      simp
    · intro i k _
      exact SFLean.Full.W.LTX037.pass_event_borel p E i.val k.val
    · intro i k _ ω η
      exact SFLean.Full.W.F2LTO025.pass_symmetric p E i.val k.val ω η
  · intro E
    refine ⟨row_laws c hc p hs e E, group_range p hs.2.2.2.2.2.2.2.2.2 E,
      measurable_embedState p E, fun _ => rfl, ?_, embedState_injective p E⟩
    intro x hx
    subst E
    exact ⟨decodeState p x, embed_decode p x⟩

end SFLean.Full.W.CC01.Adapter.Complete
