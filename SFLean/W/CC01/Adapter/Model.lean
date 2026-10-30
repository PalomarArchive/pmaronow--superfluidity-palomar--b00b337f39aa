module

public import SFLean.W.CC01.Adapter.ModelFields

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Adapter.Complete
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def seed (c : Choices) (p : SlabParams) (hs : standing p)
    (e : Marked p ≃ᵐ Coordinates p) : SFLean.SkeletonB.SurgeryModel where
  Exp := Exposed p
  X := Coordinates p
  Cell := SFLean.Full.Routes.Cell p.K.val
  envMeas := ⊤
  Path := RowPath p
  Skel := SFLean.Full.Routes.WindingSeed p.K.val
  I E := ↥(rowSet p E)
  J E := ↥(slotSet p E)
  geom := SFLean.Full.Routes.surgeryGeom p.K.val
  active := Finset.univ.image (originalCellEquiv p)
  m := p.m
  M := p.M
  mst := threshold c.toGroupChoice
  rows E :=
    { anch := fun i => originalCellEquiv p (anchor p E i.val)
      grp := fun i => groupIndex p E i.val
      A := fun i j => decide (accessibleV2 p E i.val j.val)
      Λact := Finset.univ.image (originalCellEquiv p)
      mstar := threshold c.toGroupChoice
      M := p.M }
  fiber E :=
    { K := fun i j => rowKernel p E i.val j.val
      permitted := fun i j => permitted p E i.val j.val
      ok := fun i k => {z | pass p E i.val k.val z.1 z.2} }
  router := SFLean.Full.Routes.windingRouteMap p.K.val
  cmp := ⟨123, 247^3, c.rc.R, c.rc.Rc, (zminus p).toNNReal, (zplus p).toNNReal,
    (247^3*p.m*p.M*c.Ct*D p^(-1/4 : ℝ)).toNNReal,
    (c.Ct*D p^(-1/4 : ℝ)).toNNReal⟩
  ν := exposedLaw p
  μ := (markedSlab p).map e
  skelLaw := SFLean.Full.Routes.windingLaw p.K.val
  exposed := fun q => q.val.1
  embed := embedState p
  decode := decodeState p
  cond := (conditionalKernel p).map e
  rowCode _ i := i.val.val
  slotCode _ j := j.val.val
  codedKernel := codedKernel p hs
  rowLabels E := (rowSet p E).image Fin.val
  slotLabels E := (slotSet p E).image Fin.val
  codedAnchor := codedAnchor p
  codedGroup := codedGroup p
  codedAccess := codedAccess p
  codedPermitted := codedPermitted p
  codedCheck := codedCheck p
  matchingCode := matchingCode p
  pathsCode := pathsCode p
  good := ∅
  accepted _ := 0
  averageAccepted := 0

def adapter (c : Choices) (p : SlabParams) (hs : standing p)
    (e : Marked p ≃ᵐ Coordinates p) : SurgeryAdapter p where
  seed := seed c p hs e
  stateEquiv := e.toEquiv
  expEquiv := Equiv.refl _
  pathEquiv := Equiv.refl _
  cellEquiv := originalCellEquiv p
  routeCellEquiv := Equiv.refl _
  skelEquiv := Equiv.refl _

theorem measurable_family (c : Choices) (p : SlabParams) (hs : standing p)
    (e : Marked p ≃ᵐ Coordinates p) : (seed c p hs e).MeasurableFamilyLaws := by
  refine ⟨(measurable_of_countable (fun s : Finset (Row p) => s.image Fin.val)).comp
      (measurable_rowSet p),
    (measurable_of_countable (fun s : Finset (Row p) => s.image Fin.val)).comp
      (measurable_slotSet p), measurable_codedGroup p, ?_,
    measurable_codedAccess p hs, measurable_codedPermitted p hs, measurable_codedCheck p hs,
    measurable_matchingCode p, measurable_pathsCode p, ?_⟩
  · intro n v
    change MeasurableSet {E : Exposed p | codedAnchor p E n = v}
    exact measurableSet_eq_fun (measurable_codedAnchor p n) measurable_const
  · intro E
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j h
      exact Subtype.ext (Fin.ext h)
    · intro i j h
      exact Subtype.ext (Fin.ext h)
    · change Finset.univ.image (fun i : ↥(rowSet p E) => i.val.val) = (rowSet p E).image Fin.val
      ext n
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, i.property, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    · change Finset.univ.image (fun j : ↥(slotSet p E) => j.val.val) = (slotSet p E).image Fin.val
      ext n
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j.val, j.property, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, hj⟩, rfl⟩
    · intro i
      simp only [seed, codedAnchor, codedGroup, dite_eq_left i.val.isLt, and_self]
    · intro i j
      exact ⟨by simp only [seed, codedAccess, dite_eq_left i.val.isLt, dite_eq_left j.val.isLt],
        (codedKernel_apply p hs E i.val j.val).symm,
        by simp only [seed, codedPermitted, dite_eq_left i.val.isLt, dite_eq_left j.val.isLt]⟩
    · intro i k
      simp only [seed, codedCheck, dite_eq_left i.val.isLt, dite_eq_left k.val.isLt]
    · intro y i
      simp only [seed, matchingCode, pathsCode, embedState, dite_eq_left i.val.isLt,
        ite_eq_left i.property, encodeMatching, encodePaths, dite_eq_left i.property,
        and_self]
      exact ⟨rfl, rfl⟩

end SFLean.Full.W.CC01.Adapter.Complete
