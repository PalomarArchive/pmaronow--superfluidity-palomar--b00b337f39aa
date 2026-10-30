module

public import SFLean.Full.Contrib.CC01.Model.Move.Refresh
public import SFLean.Full.Contrib.CC01.Stiffness.Routes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem measurable_lengthReal (N : ℕ) : Measurable (@lengthReal N) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_snd.fst

theorem measurable_routeArea (N : ℕ) : Measurable (@routeArea N) := by
  apply SFLean.Full.W.SGW021.measurable_of_countable_fibers
    (fun m : SFLean.Full.NCRI.Move N => routeLength m)
  · intro n
    exact measurableSet_eq_fun measurable_snd.fst measurable_const
  · intro n
    by_cases hn : n = 0
    · subst n
      have he : (fun m : {m : SFLean.Full.NCRI.Move N // routeLength m = 0} =>
          routeArea m.val) = fun _ => (0 : ℝ) := by
        funext m
        simp [routeArea, m.property, polygonArea]
      rw [he]
      exact measurable_const
    · let code (m : {m : SFLean.Full.NCRI.Move N // routeLength m = n}) :
          Fin n → Cell := fun k => routeVertex m.val k.val
      have hm : Measurable code := by
        apply Measurable.of_eval
        intro k
        exact (measurable_pi_apply k.val).comp
          (measurable_snd.snd.fst.comp measurable_subtype_coe)
      let evaluate (v : Fin n → Cell) : ℝ :=
        (polygonArea n (fun k => SFLean.Full.NCRI.center
          (v ⟨k%n,Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩))) 2
      have hh : Measurable (fun m => evaluate (code m)) :=
        (measurable_of_countable evaluate).comp hm
      convert hh using 1
      funext m
      change (polygonArea (routeLength m.val)
        (fun k => SFLean.Full.NCRI.center (routeVertex m.val k))) 2 = _
      rw [m.property]
      have heq :
          (∑ k ∈ Finset.range n,
            SFLean.Full.Defs.Paths.cross3
              (SFLean.Full.NCRI.center (routeVertex m.val k))
              (SFLean.Full.NCRI.center (routeVertex m.val ((k+1)%n)))) =
          (∑ k ∈ Finset.range n,
            SFLean.Full.Defs.Paths.cross3
              (SFLean.Full.NCRI.center (routeVertex m.val (k%n)))
              (SFLean.Full.NCRI.center (routeVertex m.val (((k+1)%n)%n)))) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hk), Nat.mod_mod]
      exact congrArg (fun v : R3 => ((1/2 : ℝ) • v) 2) heq

theorem raw_output_of_typed (H : ℕ) (c : SFLean.Full.Routes.Vertex)
    (B : Finset SFLean.Full.Routes.Vertex) (Γ : SFLean.Full.Routes.AreaSeed H)
    (γ : SFLean.Surgery.Route (SFLean.Full.Routes.surgeryGeom 0))
    (h : (SFLean.Full.Routes.areaRouteMap H c).route B Γ = some γ) :
    SFLean.Full.Routes.areaRouter H c B Γ = some γ.cells ∧
      SFLean.Full.Routes.isRoute γ.cells := by
  change SFLean.Full.Routes.typedOutput (SFLean.Full.Routes.areaRouter H c B Γ) = some γ at h
  cases he : SFLean.Full.Routes.areaRouter H c B Γ with
  | none => simp [he, SFLean.Full.Routes.typedOutput] at h
  | some P =>
    rw [he, SFLean.Full.Routes.typedOutput] at h
    split_ifs at h with hP
    · have hγ := Option.some.inj h
      subst γ
      exact ⟨rfl, hP⟩

theorem selected_route_bounds (d : Context) (hd : d.ready)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (u : SFLean.Surgery.LabeledRoute (seed d (d.standing hd) e).geom
      ((seed d (d.standing hd) e).rows x.val.1) a)
    (hr : u.R (seed d (d.standing hd) e).router
      (decodeState d.parameters x).matching Γ ≠ 0) :
    SFLean.Full.Routes.isRoute u.1.toRoute.cells ∧
      u.1.toRoute.cells.length ≤ 124*(d.H/64) ∧
      ((d.H/64 : ℕ) : ℝ)^2/250 ≤ SFLean.Full.Routes.area u.1.toRoute.cells := by
  have hsel : (SFLean.Full.Routes.areaRouteMap d.H (corner d)).route
      (SFLean.Surgery.bad ((seed d (d.standing hd) e).rows x.val.1) a
        (decodeState d.parameters x).matching) Γ = some u.1.toRoute := by
    by_contra hn
    exact hr (if_neg hn)
  obtain ⟨hraw,hvalid⟩ := raw_output_of_typed _ _ _ _ _ hsel
  have hH : 2^14 ≤ d.H := by
    exact hd.1.1.2.2.2.2.2.1.trans hd.2.2.2.2.1.2.2.1
  have hout := SFLean.Full.Contrib.CC01.Stiffness.route_chapter.2.2.2.2.1.2.1
    d.H hH (corner d) Γ
  have hb := hout.2 _ _ hraw
  exact ⟨hvalid,hb.2.1,hb.2.2.1⟩

theorem labeledMove_area (hdict : AreaRouteDictionaryStatement)
    (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a)
    (hu : SFLean.Full.Routes.isRoute u.1.toRoute.cells)
    (y : LocalState d.parameters x.val.1) :
    routeArea (labeledMove d hs e x a u y) = SFLean.Full.Routes.area u.1.toRoute.cells :=
  (hdict _ hu).symm

theorem labeledMeasure_area_bounds (hdict : AreaRouteDictionaryStatement)
    (d : Context) (hd : d.ready)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (u : SFLean.Surgery.LabeledRoute (seed d (d.standing hd) e).geom
      ((seed d (d.standing hd) e).rows x.val.1) a) :
    ∀ᵐ m ∂labeledMeasure d (d.standing hd) e x a Γ u,
      ((d.H/64 : ℕ) : ℝ)^2/250 ≤ routeArea m ∧
      lengthReal m ≤ 124*((d.H/64 : ℕ) : ℝ) ∧
      |routeArea m| ≤ (124*((d.H/64 : ℕ) : ℝ))^2/16 := by
  by_cases hr : u.R (seed d (d.standing hd) e).router
      (decodeState d.parameters x).matching Γ = 0
  · rw [labeledMeasure_zero_of_rate_zero d (d.standing hd) e x a Γ u hr]
    simp
  · obtain ⟨hvalid,hlen,harea⟩ := selected_route_bounds d hd e x a Γ u hr
    have hiso := SFLean.Full.Contrib.CC01.Stiffness.route_chapter.1.2.2.2.1.1 _ hvalid.1
    have hlenR : (u.1.toRoute.cells.length : ℝ) ≤ 124*((d.H/64 : ℕ) : ℝ) := by
      exact_mod_cast hlen
    unfold labeledMeasure
    apply (ae_map_iff (measurable_refresh_move d (d.standing hd) e x a u).aemeasurable ?_).2
    · apply Filter.Eventually.of_forall
      intro w
      rw [labeledMove_area hdict d (d.standing hd) e x a u hvalid]
      refine ⟨harea, hlenR, hiso.trans ?_⟩
      gcongr
    · exact (measurableSet_le measurable_const (measurable_routeArea d.count)).inter
        ((measurableSet_le (measurable_lengthReal d.count) measurable_const).inter
          (measurableSet_le (measurable_routeArea d.count).abs measurable_const))

end SFLean.Full.Contrib.CC01.Model.Move
