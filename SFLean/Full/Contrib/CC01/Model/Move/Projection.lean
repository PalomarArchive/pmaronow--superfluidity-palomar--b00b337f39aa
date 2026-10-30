module

public import SFLean.Full.Contrib.CC01.Model.Move.Mixture
public import SFLean.Full.Contrib.CC01.Model.Concrete.Solution

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem ready_base_seed (d : Context) (hd : d.ready) :
    base d (readyBundle d hd).data =
      seed d (d.standing hd) (stateEquiv d.parameters (d.standing hd)) := rfl

/-- Canonical selection needs only the Borel router and its first geometric law. -/
theorem canonical_laws_of_route_coding (hroute : RouteCodingStatement Concrete.F)
    (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
    SFLean.SkeletonB.GoodSetLaws (model d (Concrete.F d)) ∧
      (model d (Concrete.F d)).ConstructionLaws := by
  let S := base d (Concrete.F d)
  have hp := coordinate_projection Concrete.F Concrete.C Concrete.coordinate
  have hraw := matching_from_raw Concrete.F Concrete.C Concrete.coordinate
    Concrete.borel_coding Concrete.row_coding Concrete.raw_matching
  have hdis := coordinate_disintegration Concrete.F Concrete.C Concrete.coordinate
    Concrete.borel_coding
  have hmatch := matching Concrete.F hp Concrete.borel_coding Concrete.row_coding
    Concrete.fiber_borel hraw.1 hraw.2
    (coordinate_markov Concrete.F Concrete.C Concrete.coordinate) hdis.1 hdis.2
    Concrete.cell_geometry hLocal d hd
  have han := analytic Concrete.F Concrete.cell_geometry Concrete.distant_check
    Concrete.crossed_mass Concrete.insertion Concrete.opponent hLocal d hd
  obtain ⟨_,_,_,hr,_,_,_,h5a,_⟩ :=
    hroute hLocal SFLean.Full.W.LNX058.AreaRouteDictionaryStatement_holds d hd
  obtain ⟨B,hB,hνB,hgood⟩ := SFLean.Full.Surgery.goodFiberSelection S hmatch han h5a
  obtain ⟨q,hq⟩ := SFLean.Full.W.LTX074.exists_accepted S hmatch
    (Concrete.row_coding hLocal d hd).2.2 hr B hB hgood
  have hex : ∃ t : SFLean.Full.Torus.ConstructionData S,
      SFLean.SkeletonB.GoodSetLaws (SFLean.Full.Torus.installConstruction S t) ∧
      (SFLean.Full.Torus.installConstruction S t).ConstructionLaws :=
    ⟨(B,q,SFLean.Full.Surgery.averageKernel S.m S.skelLaw q),⟨hB,hνB,hgood⟩,hq⟩
  exact Classical.epsilon_spec hex

theorem refreshFamily_pair (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (hc : (SFLean.Full.Torus.canonicalModel (seed d hs e)).ConstructionLaws)
    (a : ℕ) (ha : a ∈ Finset.Icc 1 (seed d hs e).m)
    (z : Concrete.Coordinates d.parameters × SFLean.Full.Routes.AreaSeed d.H) :
    (refreshFamily d hs e a z).map (fun m => (source m, destination m)) =
      ((SFLean.Full.Torus.canonicalModel (seed d hs e)).accepted a (z.2,z.1)).map
        (fun y => (Concrete.project d e z.1, Concrete.project d e y)) := by
  let S := seed d hs e
  let T := SFLean.Full.Torus.canonicalModel S
  let q : Kernel (SFLean.Full.Routes.AreaSeed d.H × Concrete.Coordinates d.parameters)
      (Concrete.Coordinates d.parameters) := T.accepted a
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ v, f v ∂(refreshFamily d hs e a z).map Prod.fst) =
    ∫⁻ v, f v ∂(q (z.2,z.1)).map
      (fun y => (Concrete.project d e z.1, Concrete.project d e y))
  rw [lintegral_map hf measurable_fst,
    lintegral_map hf (measurable_const.prodMk (measurable_project d e))]
  by_cases hz : z.1.val.1 ∈ T.good
  · change (∫⁻ m, f (source m,destination m) ∂
      (if z.1.val.1 ∈ T.good then ∑ u, labeledMeasure d hs e z.1 a z.2 u else 0)) = _
    rw [if_pos hz, lintegral_finsetSum_measure]
    have he := (hc.1 a ha).2.2 z.1.val.1 hz z.2
      (fun y => f (Concrete.project d e z.1, Concrete.project d e y))
      (hf.comp (measurable_const.prodMk (measurable_project d e)))
      (decodeState d.parameters z.1)
    change (∫⁻ y, f (Concrete.project d e z.1, Concrete.project d e y)
      ∂q (z.2,embedState d.parameters z.1.val.1
        (decodeState d.parameters z.1))) = _ at he
    rw [embed_decode] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro u _
    exact lintegral_labeledMeasure d hs e z.1 a z.2 u
      (fun m => f (source m,destination m)) (hf.comp measurable_fst)
  · have hzero := (hc.1 a ha).2.1 z.1 hz z.2
    change q (z.2,z.1) = 0 at hzero
    change (∫⁻ m, f (source m,destination m) ∂
      (if z.1.val.1 ∈ T.good then ∑ u, labeledMeasure d hs e z.1 a z.2 u else 0)) = _
    rw [if_neg hz, hzero]
    simp

end SFLean.Full.Contrib.CC01.Model.Move
