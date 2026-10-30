module

public import SFLean.Full.Contrib.CC01.Model.Move.MarkedReadout
public import SFLean.Full.Contrib.CC01.Model.Move.MarkedPasting
public import SFLean.Full.Contrib.CC01.Model.Move.Assembly

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem refresh_measurable : RefreshMeasurableStatement := by
  intro hLocal d hd a _
  let hs := d.standing hd
  let e := stateEquiv d.parameters hs
  let S := seed d hs e
  have hmatching : S.MatchingLaws := seed_matching hLocal d hd
  have hF := fiber_laws d hs e
  have hcode := Route.ready_coding d hd
  have hgood := canonical_laws_of_route_coding Route.route_coding hLocal d hd
  have hB : MeasurableSet (SFLean.Full.Torus.canonicalModel S).good := by
    have hg := hgood.1.1
    change MeasurableSet (model d (bundle d).data).good at hg
    rw [bundle_ready d hd] at hg
    exact hg
  have hr : ∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ} := hcode.2.2.2.1
  have hexp : Measurable S.exposed := measurable_fst.comp measurable_subtype_coe
  apply Measure.measurable_of_measurable_coe
  intro B hBset
  let f : SFLean.Full.NCRI.Move d.count → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hBset
  have htest := measurable_markedAct S hmatching hF (embed_decode d.parameters) hr
    (fun c q => f (markedReadout d hs e c q))
    (fun c => hf.comp (measurable_markedReadout d hs e c)) a
  have hm : Measurable (fun z : S.Skel × S.X =>
      if S.exposed z.2 ∈ (SFLean.Full.Torus.canonicalModel S).good then
        markedAct S a z.1 z.2 (fun c q => f (markedReadout d hs e c q)) else 0) :=
    htest.ite (hB.preimage (hexp.comp measurable_snd)) measurable_const
  have hms := hm.comp measurable_swap
  convert hms using 1
  funext z
  change refreshFamily d hs e a z B =
    if z.1.val.1 ∈ (SFLean.Full.Torus.canonicalModel (seed d hs e)).good then
      markedAct (seed d hs e) a z.2 z.1
        (fun c q => B.indicator (fun _ => 1) (markedReadout d hs e c q)) else 0
  have hh := lintegral_refreshFamily d hs e a z f hf
  simpa only [f, lintegral_indicator_const hBset, one_mul] using hh

theorem move_projection : MoveProjectionStatement Concrete.F :=
  move_projection_of_refresh_measurable Route.route_coding refresh_measurable

theorem route_area : RouteAreaStatement Concrete.F :=
  route_area_of_refresh_measurable refresh_measurable

end SFLean.Full.Contrib.CC01.Model.Move
