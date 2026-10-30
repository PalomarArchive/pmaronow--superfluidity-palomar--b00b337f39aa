module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Moves

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def emptySeed (d : Context) : SFLean.SkeletonB.SurgeryModel := by
  let p := d.parameters
  exact {
  Exp := Exposed p
  X := Marked p
  Cell := SFLean.Full.Routes.Vertex
  envMeas := ⊤
  Path := Path
  Skel := SFLean.Full.Routes.AreaSeed d.H
  I _ := Fin 0
  J _ := Fin 0
  geom := SFLean.Full.Routes.surgeryGeom 0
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
  router := SFLean.Full.Routes.areaRouteMap d.H (corner d)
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
  codedAnchor _ _ := default
  codedGroup _ _ := 0
  codedAccess _ _ _ := false
  codedPermitted _ _ _ := ∅
  codedCheck _ _ _ := ∅
  matchingCode _ _ := 0
  pathsCode _ _ := 0
  good := ∅
  accepted _ := 0
  averageAccepted := 0 }


structure Bundle (d : Context) where
  data : Data d
  state : Marked d.parameters ≃ data.seed.X
  exposure : Exposed d.parameters ≃ data.seed.Exp

def readyBundle (d : Context) (hd : d.ready) : Bundle d := by
  let hs := d.standing hd
  let e := stateEquiv d.parameters hs
  exact {
    data := {
      seed := seed d hs e
      project := project d e
      moves := moveMeasure d hs e
      sourceRows := endpointRows (by have hN : 1 ≤ d.count := hs.2.2.1; omega)
        (moveMeasure d hs e) false (lowerRowMass d.choices.t.val)
      targetRows := endpointRows (by have hN : 1 ≤ d.count := hs.2.2.1; omega)
        (moveMeasure d hs e) true (lowerRowMass d.choices.t.val) }
    state := e.toEquiv
    exposure := Equiv.refl _ }

def emptyBundle (d : Context) : Bundle d where
  data := {
    seed := emptySeed d
    project := fun z => z.1.2.2
    moves := 0
    sourceRows := emptyRows d.count
    targetRows := emptyRows d.count }
  state := Equiv.refl _
  exposure := Equiv.refl _

def bundle (d : Context) : Bundle d :=
  if hd : d.ready then readyBundle d hd else emptyBundle d

/-- Concrete physical container data, with total definitions at unused parameters. -/
def F : Family := fun d => (bundle d).data

/-- The state extension and the identity exposure coordinates for the concrete family. -/
def C : SFLean.Full.Contrib.CC01.Model.Coordinates F where
  state d := (bundle d).state
  exposure d := (bundle d).exposure

theorem bundle_ready (d : Context) (hd : d.ready) : bundle d = readyBundle d hd :=
  dif_pos hd

end SFLean.Full.Contrib.CC01.Model.Concrete
