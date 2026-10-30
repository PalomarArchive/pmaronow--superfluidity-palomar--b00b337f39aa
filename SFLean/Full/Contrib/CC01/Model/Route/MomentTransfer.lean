module

public import SFLean.Full.Contrib.CC01.Model.Route.MomentEndpoint

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI SFLean.Full.Routes

theorem route_environment : EnvironmentStatement :=
  SFLean.Full.Contrib.CC01.Stiffness.route_chapter.2.2.2.2.2.2.1

theorem route_nominal_geometry : NominalGeometryStatement :=
  SFLean.Full.Contrib.CC01.Stiffness.route_chapter.2.2.2.1.1

theorem route_nominal_moments : NominalMomentsStatement :=
  SFLean.Full.Contrib.CC01.Stiffness.route_chapter.2.2.2.1.2

theorem route_final_moments : FinalRoutesStatement :=
  SFLean.Full.Contrib.CC01.Stiffness.route_chapter.2.2.2.2.2.2.2.2

def tiltedMoment (H : ℕ) (x : Vertex) (R Rc : ℕ) (p c ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : AreaSeed H × AreaSeed H,
    ENNReal.ofReal (Real.exp (ε * encounter R (polygon H x z.1) (polygon H x z.2) +
      zeta Rc p c * softContact Rc (polygon H x z.1) (polygon H x z.2)))
    ∂(areaLaw H).prod (areaLaw H)

theorem area_environment_tilt (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (R Rc : ℕ) (hRc : 1 ≤ Rc) (p c ε : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hq : qvalue Rc p c ≤ Real.exp (-2))
    (β : Measure (Finset Vertex)) (hβ : IsProbabilityMeasure β)
    (hrare : SFLean.Skeleton.RareEnvironment β p) :
    (∫⁻ z, momentWeight H x R Rc c ε z ∂β.prod ((areaLaw H).prod (areaLaw H))) ≤
      tiltedMoment H x R Rc p c ε := by
  letI := SFLean.Full.W.RTW063.areaLaw_probability H
  letI : MeasurableSpace (List Vertex) := ⊤
  have hP : Measurable (fun z : AreaSeed H × AreaSeed H => polygon H x z.1) :=
    ((SFLean.Full.W.RTW063.SeedLawsStatement_holds.2 H hH).2.2 x).comp measurable_fst
  have hQ : Measurable (fun z : AreaSeed H × AreaSeed H => polygon H x z.2) :=
    ((SFLean.Full.W.RTW063.SeedLawsStatement_holds.2 H hH).2.2 x).comp measurable_snd
  have hgeom : ∀ z : AreaSeed H × AreaSeed H,
      closed (polygon H x z.1) ∧ closed (polygon H x z.2) ∧
      0 < (polygon H x z.1).length ∧ 0 < (polygon H x z.2).length := by
    intro z
    exact ⟨(route_nominal_geometry.2 H hH x z.1).1,
      (route_nominal_geometry.2 H hH x z.2).1,
      polygon_length_pos _ _ _ (route_nominal_geometry.2 H hH x z.1),
      polygon_length_pos _ _ _ (route_nominal_geometry.2 H hH x z.2)⟩
  have ht := SFLean.Full.W.RTW013.TiltAveragingStatement_holds route_environment
    (AreaSeed H × AreaSeed H) ((areaLaw H).prod (areaLaw H)) 0 R Rc
    (fun z => polygon H x z.1) (fun z => polygon H x z.2) β p c ε
    (Or.inl rfl) hRc inferInstance hβ hP hQ hgeom hp hc hε hrare hq
  rw [lintegral_prod _ (measurable_momentWeight H hH x R Rc c ε).aemeasurable]
  exact ht

theorem tiltedMoment_of_nominal (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (R Rc : ℕ) (κ ξ C p c ε : ℝ) (hκ : 0 < κ) (hξ : 0 < ξ) (hC : 0 ≤ C)
    (hq : qvalue Rc p c ≤ Real.exp (-2)) (hε : 0 ≤ ε) (hεκ : 2*ε ≤ κ)
    (hζ : 2*zeta Rc p c ≤ ξ)
    (hm : momentBound ((areaLaw H).prod (areaLaw H))
      (fun z => encounter R (polygon H x z.1) (polygon H x z.2))
      (fun z => softContact Rc (polygon H x z.1) (polygon H x z.2)) κ ξ C H) :
    tiltedMoment H x R Rc p c ε ≤ ENNReal.ofReal (1+C/H) := by
  letI := SFLean.Full.W.RTW063.areaLaw_probability H
  have hs := SFLean.Full.W.RTW068.StatisticsMeasurableStatement_holds.2 H R Rc hH x
  exact SFLean.Full.W.RTW013.MomentCauchyStatement_holds (AreaSeed H × AreaSeed H)
    ((areaLaw H).prod (areaLaw H)) _ _ κ ξ C H ε (zeta Rc p c) inferInstance
    hs.1 hs.2.1 (fun z => ⟨Nat.cast_nonneg _, softContact_nonneg _ _ _⟩)
    hκ hξ hC (by exact_mod_cast (show 0 < H by omega)) hε (zeta_nonneg Rc p c hq)
    hεκ hζ hm

/-- A seed-only estimate and the numerical component expansion window at the prepared endpoint. -/
def AreaTiltEndpointStatement : Prop :=
  ∀ d : Context, d.ready → ∀ c : ℝ, 0 < c →
    qvalue d.choices.constants.Rc (endpointBase d c) c ≤ Real.exp (-2) ∧
    tiltedMoment d.H (Concrete.corner d) d.choices.constants.R d.choices.constants.Rc
      (endpointBase d c) c (d.choices.constants.κ/2) ≤
        ENNReal.ofReal (1+d.choices.constants.Cfin c/d.H)

theorem area_endpoint_of_tilt (he : AreaTiltEndpointStatement) : AreaEndpointMomentStatement := by
  intro d hd c hc β hβ _ hrare
  have hs := hd.1.2.2 d.H (height_ready d hd) (Concrete.corner d)
  have hκ : 0 < d.choices.constants.κ := hs.2.2.2.2.2.1
  have hRc : 1 ≤ d.choices.constants.Rc := by
    have hR := hs.2.2.2.1
    have hRc := hs.2.2.2.2.1
    omega
  have hh := he d hd c hc
  exact (area_environment_tilt d.H (height_ready d hd) (Concrete.corner d)
    d.choices.constants.R d.choices.constants.Rc hRc (endpointBase d c) c
    (d.choices.constants.κ/2) (endpointBase_range d hd c hc.le).1.le hc.le (by positivity)
    hh.1 β hβ hrare).trans hh.2

theorem area_moment_extension_of_tilt (he : AreaTiltEndpointStatement) :
    AreaMomentExtensionStatement := area_moment_extension_of_endpoint (area_endpoint_of_tilt he)

theorem route_moment_of_tilt (he : AreaTiltEndpointStatement) :
    RouteMomentStatement Concrete.F := route_moment_of_extension (area_moment_extension_of_tilt he)

end SFLean.Full.Contrib.CC01.Model.Route
