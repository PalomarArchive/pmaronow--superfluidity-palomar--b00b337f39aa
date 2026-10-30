module

public import SFLean.W.F2LTO020.Coding
public import SFLean.W.F2LTO020.RowCoding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO020
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem coded_cycle_gain (hcycle : CyclicWindingStatement)
    (c : Choices) (p : SlabParams) (hp : standing p) (A : SurgeryAdapter p)
    (h : EncodingAgreementV2 c p A) (z z' : Marked p)
    (hz : selected p z) (hz' : selected p z')
    (hzexp : (model A).exposed (A.stateEquiv z') = A.expEquiv (expose p z'))
    (E : (model A).Exp) (hE : E = A.expEquiv (expose p z))
    (y : SFLean.Surgery.State ((model A).I E) ((model A).J E) (model A).Path)
    (a : ℕ) (u : SFLean.Surgery.LabeledRoute (model A).geom ((model A).rows E) a)
    (ω' : (model A).I E → (model A).Path) (Γ : (model A).Skel)
    (hsrc : (model A).embed E y = A.stateEquiv z)
    (hout : (model A).embed E ⟨SFLean.Surgery.ract y.matching u.perm, ω'⟩ = A.stateEquiv z')
    (hunch : ∀ i ∉ u.selected, ω' i = y.paths i)
    (hroute : (model A).router.route (SFLean.Surgery.bad ((model A).rows E) a y.matching) Γ =
      some u.1.toRoute) :
    (1 : ℝ) ≤ phi p z' - phi p z := by
  subst E
  obtain ⟨f, hfinj, hfmem, hfsurj, hfanch, hfcodes⟩ :=
    physical_row_coding c p A h (expose p z) ⟨z, hz, rfl⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hs, _, _, _, _, _, _, _, _, _, _,
    hgeom, hcell, _, _, hrouting, _⟩
  have hrows := hs.2.2.2.2.2.2.2.2.2 (A.expEquiv (expose p z))
  have hembed := hrows.2.2.2.1 ⟨SFLean.Surgery.ract y.matching u.perm, ω'⟩
  rw [hout] at hembed
  have hexp : expose p z = expose p z' := A.expEquiv.injective (hembed.symm.trans hzexp)
  let I := u.2.rows.map f
  let P := (I.map (fun i => anchor p (expose p z) i)).map (routeCell p)
  have hmap : P.map A.routeCellEquiv = u.1.toRoute.cells := by
    dsimp only [P, I]
    simp only [List.map_map]
    have ha (i) : A.routeCellEquiv (routeCell p (anchor p (expose p z) (f i))) =
        ((model A).rows (A.expEquiv (expose p z))).anch i :=
      (hcell _).trans (hfanch i).symm
    simp_rw [Function.comp_def, ha]
    change (List.ofFn (fun k => (u.2 k).val)).map
      (((model A).rows (A.expEquiv (expose p z))).anch) = _
    rw [List.map_ofFn]
    simp only [Function.comp_def]
    have he : (fun k => ((model A).rows (A.expEquiv (expose p z))).anch (u.2 k).val) =
        (fun k => u.1.toRoute.cells[k]) := funext fun k => (u.2 k).property.1
    rw [he]
    exact List.ofFn_getElem (xs := u.1.toRoute.cells)
  let B := SFLean.Surgery.bad ((model A).rows (A.expEquiv (expose p z))) a y.matching
  let ω := A.skelEquiv.symm Γ
  have hgeneric : (model A).router.route B (A.skelEquiv ω) = some u.1.toRoute := by
    simpa only [B, ω, A.skelEquiv.apply_symm_apply] using hroute
  have hr := hrouting B ω
  rw [hgeneric] at hr
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hr
  have hphysical : SFLean.Full.Routes.windingRouter p.K.val
      {v | A.routeCellEquiv v ∈ B} ω = some P := by
    cases hh : SFLean.Full.Routes.windingRouter p.K.val {v | A.routeCellEquiv v ∈ B} ω with
    | none =>
      have hn : u.1.toRoute.cells = [] := by simpa only [hh, Option.toList_none,
        List.flatten_nil, List.map_nil] using hr
      have hl := u.1.toRoute.three_le
      simp only [hn, List.length_nil] at hl
      omega
    | some Q =>
      have hQ : u.1.toRoute.cells = Q.map A.routeCellEquiv := by
        simpa only [hh, Option.toList_some, List.flatten_cons, List.flatten_nil,
          List.append_nil] using hr
      have he : P = Q := A.routeCellEquiv.injective.list_map (hmap.trans hQ)
      rw [he]
  have hP : SFLean.Full.Routes.isRoute P := isRoute_of_coded_route p A
    (fun v w => (hgeom v w).2) hcell u.1.toRoute P hmap
      (winding_router_canonical _ ω P hphysical)
  have hsrcCodes := hfcodes y z hz hsrc
  have houtCodes := hfcodes ⟨SFLean.Surgery.ract y.matching u.perm, ω'⟩ z' hz' hout
  have hperm (i) : z'.1.2.1.val (f i) = z.1.2.1.val (I.formPerm (f i)) := by
    have hi : I.formPerm (f i) = f (u.perm i) :=
      formPerm_map f hfinj u.2.rows u.2.rows_nodup i
    rw [hi]
    apply Fin.ext
    exact (houtCodes i).1.trans (hsrcCodes (u.perm i)).1.symm
  have hpaths (i) (hi : i ∉ u.selected) : pathOf p z'.1 (f i) = pathOf p z.1 (f i) := by
    apply A.pathEquiv.injective
    exact (houtCodes i).2.trans ((hunch i hi).trans (hsrcCodes i).2.symm)
  have hmove : cycleMove p z z' I := by
    refine ⟨hz, hz', hexp, u.2.rows_nodup.map hfinj, ?_, ?_, hP, ?_, ?_⟩
    · simpa only [I, List.length_map, SFLean.Surgery.Labeling.rows, List.length_ofFn] using
        u.1.toRoute.three_le
    · intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact hfmem j
    · intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact hperm j
    · intro i hi
      by_cases hr : i ∈ rows p (expose p z)
      · obtain ⟨j, rfl⟩ := hfsurj i hr
        have hj : j ∉ u.selected := by
          intro hj
          apply hi
          exact List.mem_map.mpr ⟨j, List.mem_toFinset.mp hj, rfl⟩
        exact ⟨hpaths j hj, by simpa only [List.formPerm_apply_of_notMem hi] using hperm j⟩
      · exact frozen_eq_of_expose_eq p z z' hexp i hr
  exact cycle_increment_lower_bound hcycle p hp z z' I hmove _ ω hphysical

end SFLean.Full.W.F2LTO020
