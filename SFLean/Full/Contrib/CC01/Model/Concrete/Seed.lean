module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Fields
public import Mathlib.Algebra.Order.Round

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

/-- Lower corner of the centered inner lattice cube. -/
def corner (d : Context) : SFLean.Full.Routes.Vertex :=
  routeCellEquiv (fun i => round ((d.scale.val : ℝ)*d.point i - ((d.H : ℝ)-1)/2))

def seed (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Coordinates d.parameters) : SFLean.SkeletonB.SurgeryModel := by
  let p := d.parameters
  exact {
  Exp := Exposed p
  X := Coordinates p
  Cell := SFLean.Full.Routes.Vertex
  envMeas := ⊤
  Path := Path
  Skel := SFLean.Full.Routes.AreaSeed d.H
  I E := ↥(rowSet p E)
  J E := ↥(slotSet p E)
  geom := SFLean.Full.Routes.surgeryGeom 0
  active := (active p).image routeCellEquiv
  m := p.groups
  M := p.perCell
  mst := badThreshold d.spatial d.choices.toGroupChoice
  rows E :=
    { anch := fun i => routeCellEquiv (anchor p E i.val)
      grp := fun i => groupIndex p E i.val
      A := fun i j => decide (accessible p E i.val j.val)
      Λact := (active p).image routeCellEquiv
      mstar := badThreshold d.spatial d.choices.toGroupChoice
      M := p.perCell }
  fiber E :=
    { K := fun i j => rowKernel p E i.val j.val
      permitted := fun i j => permitted p E i.val j.val
      ok := fun i k => {z | pass p E i.val k.val z.1 z.2} }
  router := SFLean.Full.Routes.areaRouteMap d.H (corner d)
  cmp := comparison d
  ν := ((markedSlab p).map e).map (fun q => q.val.1)
  μ := (markedSlab p).map e
  skelLaw := SFLean.Full.Routes.areaLaw d.H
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
  averageAccepted := 0 }

theorem measurable_family (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Coordinates d.parameters) : (seed d hs e).MeasurableFamilyLaws := by
  let p := d.parameters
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

end SFLean.Full.Contrib.CC01.Model.Concrete
