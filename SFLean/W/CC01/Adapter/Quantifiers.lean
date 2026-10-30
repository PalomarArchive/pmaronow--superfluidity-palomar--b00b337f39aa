module

public import SFLean.Full.Contrib.CC01.Adapter.Residuals

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SFLean.Full.W.CC01.Adapter
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR SFLean.Full.Defs.Paths

def originalCellEquiv (p : SlabParams) : Cell p ≃ SFLean.Full.Routes.Cell p.K.val := by
  letI : NeZero p.K.val := ⟨p.K.ne_zero⟩
  exact
    { toFun := routeCell p
      invFun := fun v j => ⟨(v.coord j).val, ZMod.val_lt _⟩
      left_inv := by
        intro v
        funext j
        apply Fin.ext
        exact ZMod.val_natCast_of_lt (v j).isLt
      right_inv := by
        intro v
        cases v with
        | mk v =>
          apply congrArg SFLean.Full.Routes.Cell.mk
          funext j
          exact ZMod.natCast_zmod_val (v j) }

def emptySeed (p : SlabParams) : SFLean.SkeletonB.SurgeryModel where
  Exp := Exposed p
  X := Marked p
  Cell := SFLean.Full.Routes.Cell p.K.val
  envMeas := ⊤
  Path := RowPath p
  Skel := SFLean.Full.Routes.WindingSeed p.K.val
  I _ := Fin 0
  J _ := Fin 0
  geom := SFLean.Full.Routes.surgeryGeom p.K.val
  active := ∅
  m := 0
  M := 0
  mst := 0
  rows _ :=
    { anch := Fin.elim0
      grp := Fin.elim0
      A := Fin.elim0
      Λact := ∅
      mstar := 0
      M := 0 }
  fiber _ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  router := SFLean.Full.Routes.windingRouteMap p.K.val
  cmp := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  ν := 0
  μ := 0
  skelLaw := 0
  exposed _ := expose p (defaultMarked p)
  embed _ _ := defaultMarked p
  decode _ := ⟨Equiv.refl (Fin 0), Fin.elim0⟩
  cond := 0
  rowCode _ := Fin.elim0
  slotCode _ := Fin.elim0
  codedKernel := 0
  rowLabels _ := ∅
  slotLabels _ := ∅
  codedAnchor _ _ := originalCellEquiv p (fun _ => ⟨0, p.K.property⟩)
  codedGroup _ _ := 0
  codedAccess _ _ _ := false
  codedPermitted _ _ _ := ∅
  codedCheck _ _ _ := ∅
  matchingCode _ _ := 0
  pathsCode _ _ := 0
  good := ∅
  accepted _ := 0
  averageAccepted := 0

def emptyAdapter (p : SlabParams) : SurgeryAdapter p where
  seed := emptySeed p
  stateEquiv := Equiv.refl _
  expEquiv := Equiv.refl _
  pathEquiv := Equiv.refl _
  cellEquiv := originalCellEquiv p
  routeCellEquiv := Equiv.refl _
  skelEquiv := Equiv.refl _

theorem adapterConstruction_of_pointwise
    (h : SFLean.Full.Contrib.CC01.Adapter.PointwiseAdapterStatement) :
    AdapterConstructionStatementV2 := by
  let A : ∀ c : Choices, ∀ p : SlabParams, SurgeryAdapter p := fun c p =>
    if hc : PreparedV2 c ∧ ScaledInput c p then (h c hc.1 p hc.2).choose
      else emptyAdapter p
  refine ⟨A, ?_⟩
  intro c hc p hp
  dsimp only [A]
  rw [dite_eq_left ⟨hc, hp⟩]
  exact (h c hc p hp).choose_spec

theorem adapterConstruction_iff_pointwise :
    AdapterConstructionStatementV2 ↔
      SFLean.Full.Contrib.CC01.Adapter.PointwiseAdapterStatement := by
  constructor
  · rintro ⟨A, hA⟩ c hc p hp
    exact ⟨A c p, hA c hc p hp⟩
  · exact adapterConstruction_of_pointwise

end SFLean.Full.W.CC01.Adapter
