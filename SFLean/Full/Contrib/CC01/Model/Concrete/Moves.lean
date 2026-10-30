module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Seed
public import SFLean.Full.Contrib.CC01.Model.Concrete.RowData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

/-- Pathwise projection uses the inverse extension also on the unused coordinates. -/
def project (d : Context) (e : Marked d.parameters ≃ᵐ Coordinates d.parameters)
    (q : Coordinates d.parameters) : ConfigurationPath d.count := (e.symm q).1.2.2

def labeledMove (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Coordinates d.parameters)
    (x : Coordinates d.parameters) (a : ℕ)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a)
    (y : LocalState d.parameters x.val.1) : Move d.count :=
  ((project d e x, project d e (embedState d.parameters x.val.1 y)),
    (u.1.toRoute.cells.length,
      (fun k => SFLean.Full.Routes.cellEquiv 0 (u.1.toRoute.cells.getD k (default : SFLean.Full.Routes.Vertex))),
      fun k => if hk : k < u.1.toRoute.cells.length then
        (u.2 ⟨k,hk⟩).val.val else ⟨0, by have hN : 1 ≤ d.count := hs.2.2.1; omega⟩))

/-- The finite refresh law, with its outgoing rate and normalizer displayed. -/
def labeledMeasure (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Coordinates d.parameters)
    (x : Coordinates d.parameters) (a : ℕ) (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a) : Measure (Move d.count) :=
  let S := seed d hs e
  let F := S.fiber x.val.1
  let z := decodeState d.parameters x
  let τ := SFLean.Surgery.ract z.matching u.perm
  let fresh := fun w : u.selected → Path => Function.updateFinset z.paths u.selected w
  (((Measure.pi fun i : u.selected => F.K i.val (τ i.val)).withDensity
      (fun w => u.R S.router z.matching Γ / F.ZS τ u.selected z.paths *
        F.Φ u.selected (fresh w))).map
    (fun w => labeledMove d hs e x a u ⟨τ,fresh w⟩))

/-- Uniform group averaging of the genuinely labelled accepted refreshes. -/
def moveMeasure (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Coordinates d.parameters) : Measure (Move d.count) :=
  let S := seed d hs e
  let T := SFLean.Full.Torus.canonicalModel S
  (S.m : ℝ≥0∞)⁻¹ • ∑ a ∈ Finset.Icc 1 S.m,
    (S.μ.prod S.skelLaw).bind (fun z =>
      if z.1.val.1 ∈ T.good then ∑ u, labeledMeasure d hs e z.1 a z.2 u else 0)

end SFLean.Full.Contrib.CC01.Model.Concrete
