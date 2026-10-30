module

public import SFLean.Full.Fix2.LTOR.SurgeryBridge
public import SFLean.W.RTW001.AstarDictionary

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO028

open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem routeCell_surjective (p : SlabParams) : Function.Surjective (routeCell p) := by
  letI : NeZero p.K.val := ⟨p.K.property.ne'⟩
  intro x
  refine ⟨fun i => ⟨(x.coord i).val, ZMod.val_lt _⟩, ?_⟩
  cases x with
  | mk x =>
    apply congrArg SFLean.Full.Routes.Cell.mk
    funext i
    exact ZMod.natCast_zmod_val _

theorem routeCell_dist (p : SlabParams) (v w : Cell p) :
    SFLean.Full.Routes.dist (routeCell p v) (routeCell p w) = cellDist p v w := by
  rcases p with ⟨N, ⟨K, hK⟩, α, β, t, sc, m, M⟩
  cases K with
  | zero => omega
  | succ k =>
    simp only [SFLean.Full.Routes.dist, SFLean.Full.Routes.coordDist, routeCell, cellDist]
    congr 1
    funext i
    change min (Nat.dist (((v i).val : ZMod (k+1)).val)
      (((w i).val : ZMod (k+1)).val))
      ((k+1) - Nat.dist (((v i).val : ZMod (k+1)).val)
        (((w i).val : ZMod (k+1)).val)) =
      min (Nat.dist (v i).val (w i).val) ((k+1)-Nat.dist (v i).val (w i).val)
    have hv : (v i).val < k+1 := (v i).isLt
    have hw : (w i).val < k+1 := (w i).isLt
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw]

theorem encoding_dist (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (h : EncodingAgreementV2 c p A) (x y : SFLean.Full.Routes.Cell p.K.val) :
    (model A).geom.dist (A.routeCellEquiv x) (A.routeCellEquiv y) =
      SFLean.Full.Routes.dist x y := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hg,he,_⟩
  obtain ⟨v, rfl⟩ := routeCell_surjective p x
  obtain ⟨w, rfl⟩ := routeCell_surjective p y
  rw [he, he, (hg v w).1, routeCell_dist]

section Geometry
variable {C D G H : Type} [DecidableEq C] [DecidableEq D]
  (e : C ≃ D) (g : SFLean.Surgery.CellGeom C) (g' : SFLean.Surgery.CellGeom D)
  (hd : ∀ x y, g'.dist (e x) (e y) = g.dist x y)

include hd

theorem encounter_map (R : ℕ) (P Q : List C) :
    SFLean.Surgery.encounter g' R (P.map e) (Q.map e) =
      SFLean.Surgery.encounter g R P Q := by
  induction P with
  | nil => simp [SFLean.Surgery.encounter]
  | cons x P ih =>
    simp only [SFLean.Surgery.encounter, List.map_cons, List.flatMap_cons,
      List.length_append] at ih ⊢
    rw [ih, List.filter_map]
    simp only [Function.comp_def, hd, List.length_map]

def fieldEquiv (V : Finset C) : V ≃ (V.image e : Finset D) :=
  e.subtypeEquiv (fun x => by simp)

def graphEquiv (Rc : ℕ) (V : Finset C) :
    SFLean.Surgery.fieldGraph g Rc V ≃g SFLean.Surgery.fieldGraph g' Rc (V.image e) where
  toEquiv := fieldEquiv e V
  map_rel_iff' := by
    intro x y
    change ((fieldEquiv e V) x ≠ (fieldEquiv e V) y ∧
      (0 < g'.dist (e x) (e y) ∧ g'.dist (e x) (e y) ≤ Rc) ∧
      (0 < g'.dist (e y) (e x) ∧ g'.dist (e y) (e x) ≤ Rc)) ↔ _
    simp only [hd, (fieldEquiv e V).injective.ne_iff]
    rfl

theorem approaches_map (Rc : ℕ) (V : Finset C) (x : V) (P : List C) :
    (∃ w : (V.image e : Finset D),
      (SFLean.Surgery.fieldGraph g' Rc (V.image e)).Reachable ((fieldEquiv e V) x) w ∧
      ∃ z ∈ P.map e, g'.dist w z ≤ Rc) ↔
    ∃ w : V, (SFLean.Surgery.fieldGraph g Rc V).Reachable x w ∧
      ∃ z ∈ P, g.dist w z ≤ Rc := by
  constructor
  · rintro ⟨w, hw, z, hz, hdist⟩
    obtain ⟨w, rfl⟩ := (fieldEquiv e V).surjective w
    obtain ⟨z, hz, hez⟩ := List.mem_map.mp hz
    rw [← hez] at hdist
    exact ⟨w, (graphEquiv e g g' hd Rc V).reachable_iff.mp hw, z, hz, by
      simpa only [fieldEquiv, Equiv.subtypeEquiv_apply, hd] using hdist⟩
  · rintro ⟨w, hw, z, hz, hdist⟩
    exact ⟨(fieldEquiv e V) w, (graphEquiv e g g' hd Rc V).reachable_iff.mpr hw,
      e z, List.mem_map.mpr ⟨z, hz, rfl⟩, by simpa only [fieldEquiv,
        Equiv.subtypeEquiv_apply, hd] using hdist⟩

theorem Astar_map (rm : SFLean.Surgery.RouteMap g G) (rm' : SFLean.Surgery.RouteMap g' H)
    (f : G → H) (hw : ∀ ω, rm'.skelCells (f ω) = (rm.skelCells ω).map e)
    (Rc : ℕ) (V : Finset C) (ω ω' : G) :
    SFLean.Surgery.Astar rm' Rc (V.image e) (f ω) (f ω') =
      SFLean.Surgery.Astar rm Rc V ω ω' := by
  unfold SFLean.Surgery.Astar
  rw [hw, hw]
  have heq : ((V.image e).filter fun v => ∃ hv : v ∈ V.image e,
      (∃ w : (V.image e : Finset D),
        (SFLean.Surgery.fieldGraph g' Rc (V.image e)).Reachable ⟨v,hv⟩ w ∧
        ∃ z ∈ (rm.skelCells ω).map e, g'.dist w z ≤ Rc) ∧
      (∃ w : (V.image e : Finset D),
        (SFLean.Surgery.fieldGraph g' Rc (V.image e)).Reachable ⟨v,hv⟩ w ∧
        ∃ z ∈ (rm.skelCells ω').map e, g'.dist w z ≤ Rc)) =
      (V.filter fun v => ∃ hv : v ∈ V,
      (∃ w : V, (SFLean.Surgery.fieldGraph g Rc V).Reachable ⟨v,hv⟩ w ∧
        ∃ z ∈ rm.skelCells ω, g.dist w z ≤ Rc) ∧
      (∃ w : V, (SFLean.Surgery.fieldGraph g Rc V).Reachable ⟨v,hv⟩ w ∧
        ∃ z ∈ rm.skelCells ω', g.dist w z ≤ Rc)).image e := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Finset.mem_filter, Finset.mem_image, Equiv.apply_eq_iff_eq,
      exists_eq_right]
    constructor
    · rintro ⟨hx, hy, hω, hω'⟩
      have hx' : x ∈ V := by simpa using hx
      exact ⟨hx', hx', (approaches_map e g g' hd Rc V ⟨x,hx'⟩ _).mp hω,
        (approaches_map e g g' hd Rc V ⟨x,hx'⟩ _).mp hω'⟩
    · rintro ⟨hx, hx', hω, hω'⟩
      exact ⟨hx, hx,
        (approaches_map e g g' hd Rc V ⟨x,hx⟩ _).mpr hω,
        (approaches_map e g g' hd Rc V ⟨x,hx⟩ _).mpr hω'⟩
  rw [heq, Finset.card_image_of_injective _ e.injective]

end Geometry

end SFLean.Full.W.F2LTO028
