module

public import SFLean.Full.Contrib.CC01.Model.Row.GlobalOccurrences
public import SFLean.Full.Contrib.CC01.Model.Row.Intensity
public import SFLean.Full.Contrib.CC01.Model.Move.NullTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local SFLean.Surgery

def occurrenceTest {N : ℕ} (side : Bool) (f : (R3 × R3) × Path → ℝ≥0∞)
    (m : SFLean.Full.NCRI.Move N) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (routeLength m), f (occurrence side m k)

theorem measurable_occurrenceTest {N : ℕ} (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    Measurable (occurrenceTest (N := N) side f) := by
  exact SFLean.Full.W.SGW021.measurable_countable_selection routeLength
    (fun n => measurableSet_eq_fun measurable_snd.fst measurable_const)
    (fun n m => ∑ k ∈ Finset.range n, f (occurrence side m k))
    (fun n => Finset.measurable_sum _ (fun k _ => hf.comp (measurable_occurrence side k)))

theorem intensity_lintegral {N : ℕ} (M : Measure (SFLean.Full.NCRI.Move N)) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂Concrete.rowIntensity M side) = ∫⁻ m, occurrenceTest side f m ∂M := by
  change (∫⁻ z, f z ∂M.bind (occurrenceMeasure side)) = _
  rw [Measure.lintegral_bind (measurable_occurrenceMeasure side).aemeasurable hf.aemeasurable]
  apply lintegral_congr
  intro m
  simp only [occurrenceMeasure, occurrenceTest, lintegral_finsetSum_measure, lintegral_dirac' _ hf]

theorem labeledMove_occurrence_coded (d : Context) (hs : standing d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d x.val.1) a)
    (y : Concrete.LocalState d.parameters x.val.1)
    (hx : selected d.parameters ((Concrete.stateEquiv d.parameters hs).symm x))
    (hy : selected d.parameters ((Concrete.stateEquiv d.parameters hs).symm
      (Concrete.embedState d.parameters x.val.1 y)))
    (side : Bool) (k : Fin u.1.toRoute.cells.length) :
    occurrence side (Concrete.labeledMove d hs (Concrete.stateEquiv d.parameters hs) x a u y) k.val =
      coordinateRow d (u.2 k).val.val
        (if side then Concrete.embedState d.parameters x.val.1 y else x) := by
  let e := Concrete.stateEquiv d.parameters hs
  let q := Concrete.embedState d.parameters x.val.1 y
  let i := (u.2 k).val
  have hstart : (Concrete.project d e x) 0 i.val = (Concrete.project d e q) 0 i.val :=
    (Move.selected_coordinate_start d.parameters hs x hx i.val).trans
      (Move.selected_coordinate_start d.parameters hs q hy i.val).symm
  have hsrc := coordinateRow_selected d hs x hx i
  have htgt := coordinateRow_selected d hs q hy i
  cases side
  · simpa only [occurrence, rowStart, rowEnd, Concrete.labeledMove, routeLabel,
      source, destination, dif_pos k.isLt, Bool.false_eq_true, ite_false] using hsrc.symm
  · simp only [occurrence, rowStart, rowEnd, Concrete.labeledMove, routeLabel,
      source, destination, dif_pos k.isLt, ite_true]
    change (((Concrete.project d e x) 0 i.val,(Concrete.project d e q) 1 i.val),
      particle (Concrete.project d e q) i.val) = coordinateRow d i.val q
    rw [hstart]
    exact htgt.symm

theorem labeledMove_occurrenceTest_coded (d : Context) (hs : standing d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d x.val.1) a)
    (y : Concrete.LocalState d.parameters x.val.1)
    (hx : selected d.parameters ((Concrete.stateEquiv d.parameters hs).symm x))
    (hy : selected d.parameters ((Concrete.stateEquiv d.parameters hs).symm
      (Concrete.embedState d.parameters x.val.1 y)))
    (side : Bool) (f : (R3 × R3) × Path → ℝ≥0∞) :
    occurrenceTest side f (Concrete.labeledMove d hs (Concrete.stateEquiv d.parameters hs) x a u y) =
      codedRowSum d hs side f
        (Move.routeMark (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)) x.val.1 u)
        (x,Concrete.embedState d.parameters x.val.1 y) := by
  unfold occurrenceTest codedRowSum
  change (∑ k ∈ Finset.range u.1.toRoute.cells.length, _) =
    ∑ k ∈ Finset.range u.1.toRoute.cells.length, _
  apply Finset.sum_congr rfl
  intro k hk
  let k' : Fin u.1.toRoute.cells.length := ⟨k,Finset.mem_range.mp hk⟩
  rw [routeMark_naturalLabel d hs x.val.1 a u k']
  exact congrArg f (labeledMove_occurrence_coded d hs x a u y hx hy side k')

theorem qAct_readout_eq_coded (d : Context) (hs : standing d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d x.val.1) a)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (hx : Move.goodCoordinate d hs x)
    (hzero : (Concrete.localFiber d.parameters x.val.1).qAct u.selected u.perm
      (fun τ => u.R (SFLean.Full.Routes.areaRouteMap d.H (Concrete.corner d)) τ Γ)
      (fun τ ω => {q | ¬Move.goodCoordinate d hs q}.indicator (fun _ => 1)
        (Concrete.embedState d.parameters x.val.1 ⟨τ,ω⟩))
      (Concrete.decodeState d.parameters x).matching (Concrete.decodeState d.parameters x).paths = 0)
    (side : Bool) (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    let F := Concrete.localFiber d.parameters x.val.1
    let rt := fun τ => u.R (SFLean.Full.Routes.areaRouteMap d.H (Concrete.corner d)) τ Γ
    let old := Concrete.decodeState d.parameters x
    F.qAct u.selected u.perm rt
      (fun τ ω => occurrenceTest side f
        (Concrete.labeledMove d hs (Concrete.stateEquiv d.parameters hs) x a u ⟨τ,ω⟩))
      old.matching old.paths =
      F.qAct u.selected u.perm rt
        (fun τ ω => codedRowSum d hs side f
          (Move.routeMark (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)) x.val.1 u)
          (x,Concrete.embedState d.parameters x.val.1 ⟨τ,ω⟩)) old.matching old.paths := by
  let F := Concrete.localFiber d.parameters x.val.1
  have hF := Concrete.localFiber_laws d.parameters x.val.1
  let rt := fun τ => u.R (SFLean.Full.Routes.areaRouteMap d.H (Concrete.corner d)) τ Γ
  let old := Concrete.decodeState d.parameters x
  let ρ := B14.weightedRefresh F hF u.selected u.perm rt old.matching old
  let B : Set (Concrete.LocalState d.parameters x.val.1) :=
    {y | ¬Move.goodCoordinate d hs (Concrete.embedState d.parameters x.val.1 y)}
  have hB : MeasurableSet B := ((Move.measurableSet_goodCoordinate d hs).preimage
    (Concrete.measurable_embedState d.parameters x.val.1)).compl
  have hbad : ρ B = 0 := by
    have he := B14.lintegral_weightedRefresh F hF u.selected u.perm rt old.matching
      (f := B.indicator (fun _ => 1)) (measurable_const.indicator hB) old
    rw [if_pos rfl] at he
    rw [lintegral_indicator_const hB, one_mul] at he
    exact he.trans hzero
  have hae : ∀ᵐ y ∂ρ, Move.goodCoordinate d hs (Concrete.embedState d.parameters x.val.1 y) :=
    ae_iff.mpr hbad
  let h : Concrete.LocalState d.parameters x.val.1 → ℝ≥0∞ := fun y =>
    occurrenceTest side f (Concrete.labeledMove d hs (Concrete.stateEquiv d.parameters hs) x a u y)
  let g : Concrete.LocalState d.parameters x.val.1 → ℝ≥0∞ := fun y =>
    codedRowSum d hs side f
      (Move.routeMark (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)) x.val.1 u)
      (x,Concrete.embedState d.parameters x.val.1 y)
  have hh : Measurable h := (measurable_occurrenceTest side f hf).comp
    (Move.measurable_labeledMove d hs (Concrete.stateEquiv d.parameters hs) x a u)
  have hg : Measurable g := (measurable_codedRowSum d hs side f hf _).comp
    (measurable_const.prodMk (Concrete.measurable_embedState d.parameters x.val.1))
  have he : (∫⁻ y, h y ∂ρ) = ∫⁻ y, g y ∂ρ := by
    apply lintegral_congr_ae
    filter_upwards [hae] with y hy
    exact labeledMove_occurrenceTest_coded d hs x a u y hx.1 hy.1 side f
  have hl := B14.lintegral_weightedRefresh F hF u.selected u.perm rt old.matching hh old
  have hr := B14.lintegral_weightedRefresh F hF u.selected u.perm rt old.matching hg old
  rw [if_pos rfl] at hl hr
  exact hl.symm.trans (he.trans hr)

end SFLean.Full.Contrib.CC01.Model.Row
