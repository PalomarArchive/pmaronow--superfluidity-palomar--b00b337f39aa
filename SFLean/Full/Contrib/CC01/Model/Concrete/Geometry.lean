module

public import SFLean.Full.Contrib.CC01.Model.Concrete.RawTransport
public import SFLean.Proofs.Surgery.A13
public import SFLean.W.RTW001.MetricDictionary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem geometry  :
    SFLean.Surgery.GeomLaws (SFLean.Full.Routes.surgeryGeom 0) := by
  let f := SFLean.Full.Routes.cellEquiv 0
  have hd := fun x y => (SFLean.Full.W.RTW001.MetricDictionaryStatement_holds.1 x y).1
  have hf := fun x y => (SFLean.Full.W.RTW001.MetricDictionaryStatement_holds.1 x y).2
  obtain ⟨h0, hsym, htri, hface, hfsym, hsep⟩ := SFLean.Surgery.int_cell_geom_laws
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hd x x).trans (h0 (f x))
  · intro x y
    exact (hd x y).trans ((hsym (f x) (f y)).trans (hd y x).symm)
  · intro x y z
    change SFLean.Full.Routes.dist x z ≤ SFLean.Full.Routes.dist x y + SFLean.Full.Routes.dist y z
    rw [hd x z, hd x y, hd y z]
    exact htri (f x) (f y) (f z)
  · intro x y h
    exact (hd x y).trans (hface (f x) (f y) ((hf x y).1 h))
  · intro x y h
    exact (hf y x).2 (hfsym (f x) (f y) ((hf x y).1 h))
  · intro x y
    exact (congrArg (fun n => n = 0) (hd x y)).to_iff.trans
      ((hsep (f x) (f y)).trans f.injective.eq_iff)

theorem route_distance (v w : Cell) :
    SFLean.Full.Routes.dist (routeCellEquiv v) (routeCellEquiv w) = cellDistance v w := rfl

theorem ball_bound : SFLean.Surgery.BallBound (SFLean.Full.Routes.surgeryGeom 0) 123 (247^3) := by
  intro x s hs
  let f := SFLean.Full.Routes.cellEquiv 0
  have hb := SFLean.Surgery.int_cell_ball_bound 123 (f x) (s.image f) (by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact hs v hv)
  rw [Finset.card_image_of_injective s f.injective] at hb
  exact hb

def GeometryAt (d : Context) (B : Bundle d) : Prop :=
  SFLean.Surgery.GeomLaws B.data.seed.geom ∧
  SFLean.Surgery.BallBound B.data.seed.geom 123 (247^3)

theorem cell_geometry : SFLean.Full.Contrib.CC01.Model.CellGeometryStatement F := by
  intro _ d hd
  change GeometryAt d (bundle d)
  apply (congrArg (GeometryAt d) (bundle_ready d hd)).mpr
  exact ⟨geometry, ball_bound⟩

theorem distant_at (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Coordinates d.parameters) (E : Exposed d.parameters) :
    SFLean.Surgery.H1at (seed d hs e).geom ((seed d hs e).rows E)
      ((seed d hs e).fiber E) 123 := by
  intro i k _ hfar
  change 123 < cellDistance (anchor d.parameters E i.val) (anchor d.parameters E k.val) at hfar
  apply Set.eq_univ_of_forall
  rintro ⟨w,z⟩
  change pass d.parameters E i.val k.val w z
  intro hnear
  omega

def DistantAt (d : Context) (B : Bundle d) : Prop :=
  ∀ᵐ E ∂(base d B.data).ν,
    SFLean.Surgery.H1at B.data.seed.geom (B.data.seed.rows E) (B.data.seed.fiber E) 123

theorem distant_check : DistantCheckStatement F := by
  intro _ d hd
  change DistantAt d (bundle d)
  apply (congrArg (DistantAt d) (bundle_ready d hd)).mpr
  exact Filter.Eventually.of_forall (distant_at d (d.standing hd)
    (stateEquiv d.parameters (d.standing hd)))

end SFLean.Full.Contrib.CC01.Model.Concrete
