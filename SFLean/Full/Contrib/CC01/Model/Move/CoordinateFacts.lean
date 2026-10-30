module

public import SFLean.Full.Contrib.CC01.Model.Move.RefreshBorel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem selected_coordinate_eq (p : Parameters) (hs : standing p)
    (q : Concrete.Coordinates p) (hz : selected p ((stateEquiv p hs).symm q)) :
    q = selectedMap p ⟨(stateEquiv p hs).symm q,hz⟩ := by
  have h := stateEquiv_selected p hs ((stateEquiv p hs).symm q) hz
  rwa [MeasurableEquiv.apply_symm_apply] at h

theorem selected_coordinate_exposed (p : Parameters) (hs : standing p)
    (q : Concrete.Coordinates p) (hz : selected p ((stateEquiv p hs).symm q)) :
    q.val.1 = expose p ((stateEquiv p hs).symm q) :=
  congrArg (fun q : Concrete.Coordinates p => q.val.1) (selected_coordinate_eq p hs q hz)

theorem selected_coordinate_retained (p : Parameters) (hs : standing p)
    (q : Concrete.Coordinates p) (hz : selected p ((stateEquiv p hs).symm q)) :
    rowSet p q.val.1 = retained p ((stateEquiv p hs).symm q).2 := by
  rw [selected_coordinate_exposed p hs q hz, rowSet_attained p _
    ⟨(stateEquiv p hs).symm q,hz,rfl⟩]
  rfl

theorem selected_coordinate_row (p : Parameters) (hs : standing p)
    (q : Concrete.Coordinates p) (hz : selected p ((stateEquiv p hs).symm q))
    (i : ↥(rowSet p q.val.1)) :
    ((decodeState p q).matching i).val = ((stateEquiv p hs).symm q).1.2.1.val i.val ∧
    (decodeState p q).paths i = pathOf p ((stateEquiv p hs).symm q).1 i.val := by
  have hi : i.val ∈ retained p ((stateEquiv p hs).symm q).2 :=
    (selected_coordinate_retained p hs q hz) ▸ i.property
  have hm := congrArg (fun q : Concrete.Coordinates p => q.val.2.1 i.val)
    (selected_coordinate_eq p hs q hz)
  have hw := congrArg (fun q : Concrete.Coordinates p => q.val.2.2 i.val)
    (selected_coordinate_eq p hs q hz)
  constructor
  · change q.val.2.1 i.val = _
    simpa only [selectedMap,markedCoordinates,if_pos hi] using hm
  · change q.val.2.2 i.val = _
    simpa only [selectedMap,markedCoordinates,if_pos hi] using hw

theorem selected_coordinate_start (p : Parameters) (hs : standing p)
    (q : Concrete.Coordinates p) (hz : selected p ((stateEquiv p hs).symm q)) (i : Row p) :
    ((stateEquiv p hs).symm q).1.2.2 0 i = q.val.1.1.1 i := by
  have h := (hz.2.1 i).1
  have he := congrArg (fun E : Exposed p => E.1.1 i) (selected_coordinate_exposed p hs q hz)
  exact h.trans he.symm

theorem selected_coordinate_end (p : Parameters) (hs : standing p)
    (q : Concrete.Coordinates p) (hz : selected p ((stateEquiv p hs).symm q))
    (i : ↥(rowSet p q.val.1)) :
    ((stateEquiv p hs).symm q).1.2.2 1 i.val = q.val.1.1.2 ((decodeState p q).matching i).val := by
  have h := (hz.2.1 i.val).2
  have he := congrArg (fun E : Exposed p => E.1.2) (selected_coordinate_exposed p hs q hz)
  rw [(selected_coordinate_row p hs q hz i).1]
  exact h.trans (congrFun he _).symm

theorem selected_anchor_cell (p : Parameters) (z : Marked p) (hz : selected p z)
    (i : Row p) (hi : i ∈ retained p z.2) : z.1.1.1 i ∈ cell (anchor p (expose p z) i) := by
  exact ((SFLean.Full.W.LNX035.selected_tables hz).2.2 i hi).1

theorem selected_row_distance (p : Parameters) (z : Marked p) (hz : selected p z)
    (i : Row p) (hi : i ∈ retained p z.2) : dist (z.1.2.2 0 i) (z.1.2.2 1 i) ≤ 40 := by
  have hel := SFLean.Full.W.LNX038.retained_eligible p z hz i hi
  let mid : Time := ⟨1/2,by norm_num,by norm_num⟩
  have hm := hel.2.2.1.2.1 mid (by norm_num [mid])
  have hp := hel.2.2.2.2.1 mid (by norm_num [mid])
  have hm' : dist (pathOf p z.1 i 0) (pathOf p z.1 i mid) ≤ 20 := by
    rw [dist_eq_norm, norm_sub_rev]
    exact hm
  have hp' : dist (pathOf p z.1 i mid) (pathOf p z.1 i 1) ≤ 20 := hp
  calc
    _ ≤ dist (pathOf p z.1 i 0) (pathOf p z.1 i mid) +
        dist (pathOf p z.1 i mid) (pathOf p z.1 i 1) := dist_triangle _ _ _
    _ ≤ 20 + 20 := add_le_add hm' hp'
    _ = 40 := by norm_num

theorem selected_frozen_paths (p : Parameters) (z w : Marked p)
    (he : expose p z = expose p w) (i : Row p) (hi : i ∉ retained p z.2) :
    pathOf p z.1 i = pathOf p w.1 i := by
  have hret : retained p z.2 = retained p w.2 := congrArg (fun E : Exposed p => retained p E.2.2.1) he
  have hw : i ∉ retained p w.2 := hret ▸ hi
  have hz := SFLean.Full.W.LNX038.frozen_expose p z i hi
  have hw' := SFLean.Full.W.LNX038.frozen_expose p w i hw
  have hh := congrArg (fun E : Exposed p => E.2.2.2 i) he
  rw [hz,hw'] at hh
  exact congrArg Prod.snd (Sum.inr.inj hh)

theorem face_center_distance (v w : SFLean.Full.Routes.Vertex)
    (h : SFLean.Full.Routes.face v w) :
    dist (SFLean.Full.NCRI.center (SFLean.Full.Routes.cellEquiv 0 v))
      (SFLean.Full.NCRI.center (SFLean.Full.Routes.cellEquiv 0 w)) = 1 := by
  obtain ⟨i,hi,hj⟩ := h
  change (v.coord i-w.coord i).natAbs = 1 at hi
  rcases Int.natAbs_eq_iff.mp hi with hi | hi
  · have he : SFLean.Full.NCRI.center (SFLean.Full.Routes.cellEquiv 0 v) -
        SFLean.Full.NCRI.center (SFLean.Full.Routes.cellEquiv 0 w) =
        EuclideanSpace.single i (1 : ℝ) := by
      ext j
      by_cases hji : j = i
      · subst j
        change (SFLean.Full.Routes.intCoord v i : ℝ) - (SFLean.Full.Routes.intCoord w i : ℝ) = (EuclideanSpace.single i (1 : ℝ)) i
        simp only [EuclideanSpace.single_apply, if_pos rfl]
        change SFLean.Full.Routes.intCoord v i - SFLean.Full.Routes.intCoord w i = _ at hi
        exact_mod_cast hi
      · simp [SFLean.Full.NCRI.center,SFLean.Full.Routes.cellEquiv,hj j hji,hji]
    rw [dist_eq_norm,he]
    simp
  · have he : SFLean.Full.NCRI.center (SFLean.Full.Routes.cellEquiv 0 v) -
        SFLean.Full.NCRI.center (SFLean.Full.Routes.cellEquiv 0 w) =
        EuclideanSpace.single i (-1 : ℝ) := by
      ext j
      by_cases hji : j = i
      · subst j
        change (SFLean.Full.Routes.intCoord v i : ℝ) - (SFLean.Full.Routes.intCoord w i : ℝ) = (EuclideanSpace.single i (-1 : ℝ)) i
        simp only [EuclideanSpace.single_apply, if_pos rfl]
        change SFLean.Full.Routes.intCoord v i - SFLean.Full.Routes.intCoord w i = _ at hi
        exact_mod_cast hi
      · simp [SFLean.Full.NCRI.center,SFLean.Full.Routes.cellEquiv,hj j hji,hji]
    rw [dist_eq_norm,he]
    simp

end SFLean.Full.Contrib.CC01.Model.Move
