module

public import SFLean.W.F2LTO020.Acceptance
public import SFLean.W.F2LTO020.Routes
public import SFLean.Proofs.Surgery.A1

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO020
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem formPerm_map {I J : Type} [DecidableEq I] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) (L : List I) (hL : L.Nodup) (i : I) :
    (L.map f).formPerm (f i) = f (L.formPerm i) := by
  by_cases hi : i ∈ L
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    have hs := List.formPerm_apply_getElem L hL k hk
    rw [hs]
    have hm := List.formPerm_apply_getElem (L.map f) (hL.map hf) k (by simpa using hk)
    rw [List.getElem_map] at hm
    simpa only [List.length_map, List.getElem_map] using hm
  · have hj : f i ∉ L.map f := by simpa only [List.mem_map, hf.eq_iff, exists_eq_right] using hi
    rw [List.formPerm_apply_of_notMem hi, List.formPerm_apply_of_notMem hj]

theorem frozen_eq_of_expose_eq (p : SlabParams) (z z' : Marked p)
    (he : expose p z = expose p z') (i : Row p) (hi : i ∉ retained p z.2) :
    pathOf p z'.1 i = pathOf p z.1 i ∧ z'.1.2.1.val i = z.1.2.1.val i := by
  have halloc : z.2 = z'.2 := congrArg (fun E : Exposed p => E.2.2.1) he
  have hi' : i ∉ retained p z'.2 := by rwa [← halloc]
  have hh := congrArg (fun E : Exposed p => E.2.2.2 i) he
  have hp : (z.1.2.1.val i, pathOf p z.1 i) = (z'.1.2.1.val i, pathOf p z'.1 i) :=
    Sum.inr.inj (by simpa only [expose, hi, hi', ↓reduceIte] using hh)
  exact ⟨(congrArg Prod.snd hp).symm, (congrArg Prod.fst hp).symm⟩

theorem fin_coordDist (K : ℕ) (hK : 0 < K) (v w : Fin 3 → Fin K) (c : Fin 3) :
    SFLean.Full.Routes.coordDist ⟨fun j => ((v j).val : ZMod K)⟩
      ⟨fun j => ((w j).val : ZMod K)⟩ c =
      min (Nat.dist (v c).val (w c).val) (K - Nat.dist (v c).val (w c).val) := by
  cases K with
  | zero => omega
  | succ k =>
    simp only [SFLean.Full.Routes.coordDist, ZMod.val_natCast_of_lt (v c).isLt,
      ZMod.val_natCast_of_lt (w c).isLt]

theorem routeCell_face (p : SlabParams) (v w : Cell p) :
    SFLean.Full.Routes.face (routeCell p v) (routeCell p w) ↔ face p v w := by
  letI : NeZero p.K.val := ⟨p.K.property.ne'⟩
  have hv (c : Fin 3) : ((v c).val : ZMod p.K.val).val = (v c).val :=
    ZMod.val_natCast_of_lt (v c).isLt
  have hw (c : Fin 3) : ((w c).val : ZMod p.K.val).val = (w c).val :=
    ZMod.val_natCast_of_lt (w c).isLt
  have hc (c : Fin 3) :
      (routeCell p v).coord c = (routeCell p w).coord c ↔ v c = w c := by
    constructor
    · intro h
      apply Fin.ext
      have hh := congrArg ZMod.val h
      simpa only [routeCell, hv, hw] using hh
    · intro h
      simp only [routeCell, h]
  have hd (c : Fin 3) : SFLean.Full.Routes.coordDist (routeCell p v) (routeCell p w) c =
      min (Nat.dist (v c).val (w c).val) (p.K.val - Nat.dist (v c).val (w c).val) :=
    fin_coordDist p.K.val p.K.property v w c
  simp only [SFLean.Full.Routes.face, face, hd, hc]

theorem isRoute_of_coded_route (p : SlabParams) (A : SurgeryAdapter p)
    (hg : ∀ v w, (model A).geom.face (A.cellEquiv v) (A.cellEquiv w) ↔ face p v w)
    (hc : ∀ v, A.routeCellEquiv (routeCell p v) = A.cellEquiv v)
    (γ : SFLean.Surgery.Route (model A).geom) (P : List (SFLean.Full.Routes.Cell p.K.val))
    (hP : P.map A.routeCellEquiv = γ.cells) (hcanon : SFLean.Full.Routes.canonical P = P) :
    SFLean.Full.Routes.isRoute P := by
  have hinv (v : SFLean.Full.Routes.Cell p.K.val) :
      routeCell p (A.cellEquiv.symm (A.routeCellEquiv v)) = v := by
    apply A.routeCellEquiv.injective
    rw [hc, A.cellEquiv.apply_symm_apply]
  have hface (v w : SFLean.Full.Routes.Cell p.K.val) :
      (model A).geom.face (A.routeCellEquiv v) (A.routeCellEquiv w) ↔
        SFLean.Full.Routes.face v w := by
    have h := (hg (A.cellEquiv.symm (A.routeCellEquiv v))
      (A.cellEquiv.symm (A.routeCellEquiv w))).trans
        (routeCell_face p _ _).symm
    simpa only [A.cellEquiv.apply_symm_apply, hinv] using h
  have hlen : P.length = γ.cells.length := by simpa only [List.length_map] using congrArg List.length hP
  refine ⟨?_, ?_, ?_, hcanon⟩
  · intro k hk
    have hγ := γ.adj k (by omega)
    have hmod : (k + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
    have hf : SFLean.Full.Routes.face P[k] P[(k + 1) % P.length] := by
      apply (hface _ _).mp
      simpa only [← hP, List.length_map, List.getElem_map] using hγ
    simpa only [SFLean.Full.Routes.atCell, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (Nat.mod_lt _ (by omega : 0 < P.length)), Option.getD_some] using hf
  · exact (hP.symm ▸ γ.nodup).of_map
  · rw [hlen]
    exact γ.three_le

end SFLean.Full.W.F2LTO020
