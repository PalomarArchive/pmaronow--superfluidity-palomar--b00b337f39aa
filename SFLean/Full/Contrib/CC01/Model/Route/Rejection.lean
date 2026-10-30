module

public import SFLean.Full.Contrib.CC01.Model.Route.Localization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI SFLean.Full.Routes

theorem environment_top : (inferInstance : MeasurableSpace (Finset Vertex)) = ⊤ := by
  apply le_antisymm le_top
  intro s _
  exact MeasurableSet.of_discrete

theorem rejection_all_fields (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (rc : SFLean.Skeleton.RouteConstants)
    (hs : SFLean.Skeleton.H5 (areaModel H x) (cubeCells H x) H rc)
    (β : Measure (Finset Vertex)) (hβ : IsProbabilityMeasure β) (p : ℝ)
    (hp : 0 ≤ p) (hpp : p ≤ rc.p0) (hrare : SFLean.Skeleton.RareEnvironment β p) :
    (∫⁻ B, areaLaw H {ω | areaRouter H x B ω = none} ∂β) ≤
      ENNReal.ofReal (rc.Cacc*p) := by
  letI := hβ
  let b := β.map (restrictCube H x)
  have hbb : IsProbabilityMeasure b :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 hβ
  have hh := hs.2.2.2.2.2.2.2.2.2.2.2.1 b p hbb hp hpp
    (restrictCube_support H x β) (restrictCube_rare H x β p hrare)
  have hm : Measurable (fun B : Finset Vertex => areaLaw H {ω | areaRouter H x B ω = none}) :=
    measurable_of_countable _
  change (∫⁻ B, areaLaw H {ω | areaRouter H x B ω = none} ∂b) ≤ _ at hh
  rw [show b = β.map (restrictCube H x) from rfl,
    lintegral_map hm (measurable_of_countable _)] at hh
  exact (lintegral_mono fun B => measure_mono (rejection_subset H hH x B)).trans hh

def RejectionAt (d : Context) (B : Concrete.Bundle d) : Prop :=
  SFLean.SkeletonB.H5b (base d B.data) (surgeryConstants d.choices.toRouteChoice)

theorem typed_rejection_all_fields (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (rc : SFLean.Skeleton.RouteConstants)
    (hs : SFLean.Skeleton.H5 (areaModel H x) (cubeCells H x) H rc)
    (β : Measure (Finset Vertex)) (hβ : IsProbabilityMeasure β) (p : ℝ)
    (hp : 0 ≤ p) (hpp : p ≤ rc.p0) (hrare : SFLean.Skeleton.RareEnvironment β p) :
    (β.prod (areaLaw H)) {z : Finset Vertex × AreaSeed H |
      typedOutput (areaRouter H x z.1 z.2) = none} ≤ ENNReal.ofReal (rc.Cacc*p) := by
  letI := SFLean.Full.W.RTW063.areaLaw_probability H
  have he : {z : Finset Vertex × AreaSeed H |
      typedOutput (areaRouter H x z.1 z.2) = none} =
      {z | areaRouter H x z.1 z.2 = none} := by
    ext z
    exact SFLean.Full.W.RTW002.typedOutput_eq_iff _
      (fun P hP => area_valid H hH _ _ _ P hP) none
  have hm : MeasurableSet {z : Finset Vertex × AreaSeed H |
      areaRouter H x z.1 z.2 = none} :=
    hs.2.1.2.2 (show @MeasurableSet (Option (List Vertex)) ⊤ {none} from trivial)
  rw [he, Measure.prod_apply hm]
  exact rejection_all_fields H hH x rc hs β hβ p hp hpp hrare

theorem ready_rejection (d : Context) (hd : d.ready) :
    RejectionAt d (Concrete.readyBundle d hd) := by
  have hH := height_ready d hd
  have hs := hd.1.2.2 d.H hH (Concrete.corner d)
  have ht : letI : MeasurableSpace (Finset Vertex) := ⊤
      ∀ β : Measure (Finset Vertex), IsProbabilityMeasure β →
      ∀ p ∈ Icc (0 : ℝ) 1, p ≤ d.choices.constants.p0 →
      SFLean.Skeleton.RareEnvironment β p →
      (β.prod (areaLaw d.H)) {z : Finset Vertex × AreaSeed d.H |
        typedOutput (areaRouter d.H (Concrete.corner d) z.1 z.2) = none} ≤
        ENNReal.ofReal (d.choices.constants.Cacc*p) := by
    rw [← environment_top]
    intro β hβ p hp hpp hrare
    exact typed_rejection_all_fields d.H hH (Concrete.corner d) d.choices.constants hs
      β hβ p hp.1 hpp hrare
  intro β hβ p hp hpp hpres
  exact ht β hβ p hp hpp hpres.2

theorem route_rejection : RouteRejectionStatement Concrete.F := by
  intro _ d hd
  change RejectionAt d (Concrete.bundle d)
  exact (congrArg (RejectionAt d) (Concrete.bundle_ready d hd)).mpr (ready_rejection d hd)

end SFLean.Full.Contrib.CC01.Model.Route
