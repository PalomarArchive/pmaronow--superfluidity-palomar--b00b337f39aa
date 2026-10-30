module

public import SFLean.Full.Contrib.CC01.Model.Move.RefreshBorel
public import SFLean.W.CC01.Like.Solution
public import SFLean.W.SGW014.Disintegration

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem canonical_seed_laws (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    let S := SFLean.Full.Torus.canonicalModel
      (seed d (d.standing hd) (stateEquiv d.parameters (d.standing hd)))
    SFLean.SkeletonB.GoodSetLaws S ∧ S.ConstructionLaws := by
  have h := canonical_laws_of_route_coding Route.route_coding hLocal d hd
  change SFLean.SkeletonB.GoodSetLaws (model d (bundle d).data) ∧
    (model d (bundle d).data).ConstructionLaws at h
  rw [bundle_ready d hd] at h
  exact h

theorem accepted_image_ac (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    let S := SFLean.Full.Torus.canonicalModel
      (seed d (d.standing hd) (stateEquiv d.parameters (d.standing hd)))
    S.μ.bind S.averageAccepted ≪ S.μ := by
  let S := SFLean.Full.Torus.canonicalModel
    (seed d (d.standing hd) (stateEquiv d.parameters (d.standing hd)))
  have hM : S.MatchingLaws := seed_matching hLocal d hd
  obtain ⟨hg,hc⟩ := canonical_seed_laws hLocal d hd
  have hr : ∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ} :=
    (Route.ready_coding d hd).2.2.2.1
  have hs : IsProbabilityMeasure S.skelLaw := SFLean.Full.W.RTW063.areaLaw_probability d.H
  letI := hs
  have hL (a) : Measurable (Function.uncurry (S.likelihood a)) :=
    SFLean.Full.W.CC01.Like.measurable_likelihood S hM hc.2.2 hg.1 hr a
  have hD (a) : Measurable (S.groupDensity a) := (hL a).lintegral_prod_left
  have hden : Measurable S.density :=
    measurable_const.mul (Finset.measurable_sum _ (fun a _ => hD a))
  have hf := SFLean.Full.Surgery.fixedFiber S
  have hj := SFLean.Full.W.SGW024.JointKernelStatement_holds S hL hD hden hf
  exact SFLean.Full.W.SGW014.accepted_comp_ac S.μ S.averageAccepted
    (SFLean.Full.W.SGW014.global_image_ac S hf hj hM hg hc hr hs)

end SFLean.Full.Contrib.CC01.Model.Move
