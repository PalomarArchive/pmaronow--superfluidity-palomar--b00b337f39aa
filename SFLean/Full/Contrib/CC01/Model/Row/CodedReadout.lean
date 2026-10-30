module

public import SFLean.Full.Contrib.CC01.Model.Row.RefreshRows
public import SFLean.Full.Contrib.CC01.Model.Move.CoordinateFacts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local SFLean.Surgery

def coordinateRow (d : Context) (i : Fin d.count) (q : Concrete.Coordinates d.parameters) :
    (R3 × R3) × Path :=
  ((q.val.1.1.1 i,q.val.1.1.2 (q.val.2.1 i)),q.val.2.2 i)

theorem measurable_coordinateRow (d : Context) (i : Fin d.count) : Measurable (coordinateRow d i) := by
  have hs : Measurable (fun q : Concrete.Coordinates d.parameters => q.val.1.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.fst.fst.comp measurable_subtype_coe)
  have he : Measurable (fun z : (Fin d.count → R3) × Fin d.count => z.1 z.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  have ht : Measurable (fun q : Concrete.Coordinates d.parameters => q.val.1.1.2 (q.val.2.1 i)) :=
    he.comp ((measurable_fst.fst.snd.comp measurable_subtype_coe).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.fst.comp measurable_subtype_coe)))
  exact (hs.prodMk ht).prodMk
    ((measurable_pi_apply i).comp (measurable_snd.snd.comp measurable_subtype_coe))

def codedRowSum (d : Context) (hs : standing d.parameters) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞)
    (c : Move.Marks (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)))
    (q : Concrete.Coordinates d.parameters × Concrete.Coordinates d.parameters) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range c.1.length,
    f (coordinateRow d (Move.naturalLabel d.count (by have hN : 1 ≤ d.count := hs.2.2.1; omega)
      (c.2.getD k 0)) (if side then q.2 else q.1))

theorem measurable_codedRowSum (d : Context) (hs : standing d.parameters) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f)
    (c : Move.Marks (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs))) :
    Measurable (codedRowSum d hs side f c) := by
  apply Finset.measurable_sum
  intro k _
  apply hf.comp
  apply (measurable_coordinateRow d _).comp
  cases side
  · exact measurable_fst
  · exact measurable_snd

theorem coordinateRow_embed (d : Context) (E : Exposed d.parameters)
    (y : Concrete.LocalState d.parameters E) (i : ↥(Concrete.rowSet d.parameters E)) :
    coordinateRow d i.val (Concrete.embedState d.parameters E y) =
      (fiberEndpoints d E y.matching i,y.paths i) := by
  simp only [coordinateRow, Concrete.embedState, Concrete.encodeMatching,
    Concrete.encodePaths, dif_pos i.property, fiberEndpoints]

theorem routeMark_naturalLabel (d : Context) (hs : standing d.parameters)
    (E : Exposed d.parameters) (a : ℕ)
    (u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a)
    (k : Fin u.1.toRoute.cells.length) :
    Move.naturalLabel d.count (by have hN : 1 ≤ d.count := hs.2.2.1; omega)
      ((Move.routeMark (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)) E u).2.getD k.val 0) =
      (u.2 k).val.val := by
  have he : ((Move.routeMark (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)) E u).2.getD k.val 0) =
      (u.2 k).val.val.val := by
    simp only [Move.routeMark, Labeling.rows, List.map_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using k.isLt)]
    simp only [List.getElem_ofFn]
    rfl
  have hn : (u.2 k).val.val.val < d.count := (u.2 k).val.val.isLt
  simp only [he, Move.naturalLabel, dif_pos hn]
  rfl

theorem codedRowSum_embed (d : Context) (hs : standing d.parameters)
    (E : Exposed d.parameters) (a : ℕ)
    (u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a)
    (x y : Concrete.LocalState d.parameters E) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) :
    codedRowSum d hs side f (Move.routeMark
      (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)) E u)
      (Concrete.embedState d.parameters E x, Concrete.embedState d.parameters E y) =
      ∑ k : Fin u.1.toRoute.cells.length,
        fiberRowTest d E (u.2 k).val f
          (if side then y.matching else x.matching) (if side then y.paths else x.paths) := by
  unfold codedRowSum
  change (∑ k ∈ Finset.range u.1.toRoute.cells.length, _) = _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [routeMark_naturalLabel d hs E a u k]
  cases side <;> exact congrArg f (coordinateRow_embed d E _ (u.2 k).val)

theorem coordinateRow_selected (d : Context) (hs : standing d.parameters)
    (q : Concrete.Coordinates d.parameters)
    (hq : selected d.parameters ((Concrete.stateEquiv d.parameters hs).symm q))
    (i : ↥(Concrete.rowSet d.parameters q.val.1)) :
    coordinateRow d i.val q =
      (((Concrete.project d (Concrete.stateEquiv d.parameters hs) q) 0 i.val,
        (Concrete.project d (Concrete.stateEquiv d.parameters hs) q) 1 i.val),
        particle (Concrete.project d (Concrete.stateEquiv d.parameters hs) q) i.val) := by
  have hs0 := Move.selected_coordinate_start d.parameters hs q hq i.val
  have hs1 := Move.selected_coordinate_end d.parameters hs q hq i
  have hw := (Move.selected_coordinate_row d.parameters hs q hq i).2
  exact Prod.ext (Prod.ext hs0.symm hs1.symm) hw

end SFLean.Full.Contrib.CC01.Model.Row
