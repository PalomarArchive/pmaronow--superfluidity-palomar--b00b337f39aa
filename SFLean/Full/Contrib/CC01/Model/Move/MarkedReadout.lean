module

public import SFLean.Full.Contrib.CC01.Model.Move.MarkedAction
public import SFLean.Full.Contrib.CC01.Model.Move.Projection
public import SFLean.Full.Contrib.CC01.Model.Route.Coding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete
open SFLean.Surgery

theorem seed_matching (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    (seed d (d.standing hd) (stateEquiv d.parameters (d.standing hd))).MatchingLaws := by
  have hp := coordinate_projection Concrete.F Concrete.C Concrete.coordinate
  have hraw := matching_from_raw Concrete.F Concrete.C Concrete.coordinate
    Concrete.borel_coding Concrete.row_coding Concrete.raw_matching
  have hdis := coordinate_disintegration Concrete.F Concrete.C Concrete.coordinate
    Concrete.borel_coding
  have hm := matching Concrete.F hp Concrete.borel_coding Concrete.row_coding
    Concrete.fiber_borel hraw.1 hraw.2
    (coordinate_markov Concrete.F Concrete.C Concrete.coordinate) hdis.1 hdis.2
    Concrete.cell_geometry hLocal d hd
  change (base d (bundle d).data).MatchingLaws at hm
  rw [bundle_ready d hd] at hm
  exact hm

def naturalLabel (N : ℕ) (hN : 0 < N) (n : ℕ) : Fin N :=
  if hn : n < N then ⟨n,hn⟩ else ⟨0,hN⟩

def markedReadout (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (c : Marks (seed d hs e))
    (z : Concrete.Coordinates d.parameters × Concrete.Coordinates d.parameters) :
    SFLean.Full.NCRI.Move d.count :=
  ((Concrete.project d e z.1,Concrete.project d e z.2),
    (c.1.length,
      (fun k => SFLean.Full.Routes.cellEquiv 0
        (c.1.getD k (default : SFLean.Full.Routes.Vertex))),
      fun k => naturalLabel d.count (by have hN : 1 ≤ d.count := hs.2.2.1; omega)
        (c.2.getD k 0)))

theorem measurable_markedReadout (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (c : Marks (seed d hs e)) : Measurable (markedReadout d hs e c) :=
  (((measurable_project d e).comp measurable_fst).prodMk
    ((measurable_project d e).comp measurable_snd)).prodMk measurable_const

theorem labeledMove_markedReadout (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : LabeledRoute (seed d hs e).geom ((seed d hs e).rows x.val.1) a)
    (y : LocalState d.parameters x.val.1) :
    labeledMove d hs e x a u y =
      markedReadout d hs e (routeMark (seed d hs e) x.val.1 u)
        (x,embedState d.parameters x.val.1 y) := by
  dsimp only [labeledMove,markedReadout,routeMark]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext k
  by_cases hk : k < u.1.toRoute.cells.length
  · change (if h : k < u.1.toRoute.cells.length then (u.2 ⟨k,h⟩).val.val else _) =
      naturalLabel d.count _ ((u.2.rows.map (fun i => i.val.val)).getD k 0)
    rw [dif_pos hk]
    have he : ((u.2.rows.map (fun i => i.val.val)).getD k 0) = (u.2 ⟨k,hk⟩).val.val := by
      simp only [Labeling.rows, List.map_ofFn]
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hk)]
      simp only [List.getElem_ofFn]
      rfl
    rw [he]
    have hn : (u.2 ⟨k,hk⟩).val.val.val < d.count := (u.2 ⟨k,hk⟩).val.val.isLt
    rw [naturalLabel, dif_pos hn]
    rfl
  · change (if h : k < u.1.toRoute.cells.length then (u.2 ⟨k,h⟩).val.val else _) =
      naturalLabel d.count _ ((u.2.rows.map (fun i => i.val.val)).getD k 0)
    rw [dif_neg hk, List.getD_eq_default _ _ (by
      simpa only [List.length_map, Labeling.rows, List.length_ofFn] using (Nat.le_of_not_gt hk))]
    have hn : 0 < d.count := by have hN : 1 ≤ d.count := hs.2.2.1; omega
    rw [naturalLabel, dif_pos hn]

theorem lintegral_refreshFamily (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters) (a : ℕ)
    (z : Concrete.Coordinates d.parameters × SFLean.Full.Routes.AreaSeed d.H)
    (f : SFLean.Full.NCRI.Move d.count → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ m, f m ∂refreshFamily d hs e a z) =
      if z.1.val.1 ∈ (SFLean.Full.Torus.canonicalModel (seed d hs e)).good then
        markedAct (seed d hs e) a z.2 z.1
          (fun c q => f (markedReadout d hs e c q)) else 0 := by
  unfold refreshFamily
  split_ifs
  · rw [lintegral_finsetSum_measure]
    apply Finset.sum_congr rfl
    intro u _
    rw [lintegral_labeledMeasure d hs e z.1 a z.2 u f hf]
    congr 1
    funext τ ω
    exact congrArg f (labeledMove_markedReadout d hs e z.1 a u ⟨τ,ω⟩)
  · simp

end SFLean.Full.Contrib.CC01.Model.Move
